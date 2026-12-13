import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

/-!
# Unknown-base i.i.d. graph balancing

The public statements are Hidden.Family.finite_gap and
Hidden.Family.separation. The model is defined in Section 20.
-/

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

/-! ## 1. Finite uniform expectations and product independence -/

namespace Hidden

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma yes {P : Prop} (h : P) : flag P = 1 := if_pos h
@[simp] lemma no {P : Prop} (h : ¬P) : flag P = 0 := if_neg h
lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
lemma flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num
lemma flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · rw [yes hp, yes (h hp)]
  · rw [no hp]; exact flag_nn _
lemma flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases hp : P <;> simp [hp,flag]

def mean {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

variable {Ω Γ ι : Type} [Fintype Ω] [Fintype Γ]

lemma mean_congr {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) : mean f = mean g :=
  congrArg mean (funext h)

lemma mean_le {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun w _ => h w)) (Nat.cast_nonneg _)

lemma mean_nn {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg (fun w _ => h w)) (Nat.cast_nonneg _)

@[simp] lemma mean_const [Nonempty Ω] (c : ℝ) : mean (fun _ : Ω => c) = c := by
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [mean, hp, mul_div_cancel_left₀]

@[simp] lemma mean_add (f g : Ω → ℝ) :
    mean (fun w => f w + g w) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]
@[simp] lemma mean_sub (f g : Ω → ℝ) :
    mean (fun w => f w - g w) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

lemma mean_smul (c : ℝ) (f : Ω → ℝ) :
    mean (fun w => c * f w) = c * mean f := by
  simp only [mean, ←mul_sum, mul_div_assoc]

lemma mean_smul' (c : ℝ) (f : Ω → ℝ) :
    mean (fun w => f w * c) = mean f * c := by
  simp only [mean, ←sum_mul, div_mul_eq_mul_div]

lemma mean_sum (s : Finset ι) (f : Ω → ι → ℝ) :
    mean (fun w => ∑ i ∈ s, f w i) = ∑ i ∈ s, mean (fun w => f w i) := by
  simp only [mean, ← Finset.sum_div]
  rw [sum_comm]

lemma mean_equiv (e : Ω ≃ Γ) (f : Γ → ℝ) :
    mean (fun w => f (e w)) = mean f := by
  simp only [mean, e.sum_comp, Fintype.card_congr e]

lemma mean_pair (f : Ω × Γ → ℝ) :
    mean f = mean (fun x => mean (fun y => f (x,y))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div]
  rw [div_div, mul_comm]

lemma mean_comm (f : Ω → Γ → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean, ← Finset.sum_div, div_div]
  rw [sum_comm, mul_comm]

lemma flag_exists_le (s : Finset ι) (P : ι → Prop) :
    flag (∃ i ∈ s, P i) ≤ ∑ i ∈ s, flag (P i) := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i, hi, hpi⟩ := h
    exact (flag_mono (fun _ => hpi)).trans (single_le_sum (f := fun j => flag (P j))
      (fun j _ => flag_nn _) hi)
  · rw [no h]; exact sum_nonneg (fun _ _ => flag_nn _)

lemma flag_exists_all [Fintype ι] (P : ι → Prop) :
    flag (∃ i, P i) ≤ ∑ i, flag (P i) := by simpa using flag_exists_le univ P

lemma mean_filter (P : Ω → Prop) :
    mean (fun w => flag (P w)) = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  simp [mean,flag,sum_boole]
lemma mean_eq (a : Ω) : mean (fun w => flag (w = a)) = 1 / (Fintype.card Ω : ℝ) := by
  simp [mean,flag]

lemma mean_pi_first {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty β] (i : α) (f : β → ℝ) :
    mean (fun z : α → β => f (z i)) = mean f := by
  let e := Equiv.funSplitAt i β
  have h := mean_equiv e (fun p => f p.1)
  rw [mean_pair (fun p : β × ({j // j ≠ i} → β) => f p.1)] at h
  simp only [mean_const] at h
  exact h

lemma mean_split {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty β] (i : α) (f : β → ℝ) (g : (α → β) → ℝ)
    (hg : ∀ z z', (∀ j, j ≠ i → z j = z' j) → g z = g z') :
    mean (fun z : α → β => f (z i) * g z) = mean f * mean g := by
  let e := Equiv.funSplitAt i β
  obtain ⟨b⟩ := ‹Nonempty β›
  let k (u : {j // j ≠ i} → β) := g (e.symm (b,u))
  have symm (u : {j // j ≠ i} → β) (x : β) : g (e.symm (x,u)) = k u := by
    apply hg
    intro j hj
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have hh : mean g = mean k := by
    rw [← mean_equiv e.symm g, mean_pair]
    simp only [symm, mean_const]
  rw [hh, ← mean_equiv e.symm (fun z => f (z i) * g z), mean_pair]
  simp only [symm, show ∀ (x : β) u, e.symm (x,u) i = x from by
    intro x u; simp [e,Equiv.funSplitAt,Equiv.piSplitAt], mean_smul, mean_smul']

lemma mean_two {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty β] (i j : α) (h : i ≠ j) (f : β → β → ℝ) :
    mean (fun z : α → β => f (z i) (z j)) = mean (fun x => mean (f x)) := by
  let e := Equiv.funSplitAt i β
  rw [← mean_equiv e.symm (fun z => f (z i) (z j)),mean_pair]
  apply mean_congr
  intro x
  rw [← mean_pi_first (α:={k // k ≠ i}) ⟨j,Ne.symm h⟩ (f x)]
  apply mean_congr
  intro u
  simp [e,Equiv.funSplitAt,Equiv.piSplitAt,Ne.symm h]

lemma mean_distinct_prod {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty β] (s : Finset ι) (r : ι → α) (f : ι → β → ℝ)
    (hinj : Set.InjOn r s) :
    mean (fun z : α → β => ∏ i ∈ s, f i (z (r i))) = ∏ i ∈ s, mean (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    rw [mean_split (r i) (f i) (fun z => ∏ j ∈ s, f j (z (r j)))]
    · rw [ih (hinj.mono (by exact_mod_cast Finset.coe_subset.mpr (subset_insert i s)))]
    · intro z z' h
      apply prod_congr rfl
      intro j hj
      have hne : r j ≠ r i := fun he => hi ((hinj (mem_insert_of_mem hj)
        (mem_insert_self i s) he) ▸ hj)
      rw [h (r j) hne]
end Hidden

/-! ## 2. A law for the first useful arrival -/

namespace Hidden

variable {S : Type} [Fintype S] [Nonempty S] {T : ℕ}

def Past (H : S → Prop) (z : Fin T → S) (t : Fin T) : Prop :=
  ∀ s, s < t → ¬ H (z s)

def Never (H : S → Prop) (z : Fin T → S) : Prop := ∀ t, ¬H (z t)

def First (H B : S → Prop) (z : Fin T → S) (t : Fin T) : Prop :=
  B (z t) ∧ Past H z t

omit [Fintype S] [Nonempty S] in
lemma first_count (H : S → Prop) (z : Fin T → S) :
    (∑ t, flag (First H H z t)) = 1 - flag (Never H z) := by
  by_cases he : Never H z
  · rw [yes he, sub_self]
    apply sum_eq_zero
    exact fun t _ => no fun h => he t h.1
  · have hx : ∃ t, H (z t) := by
      by_contra! h
      exact he h
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image
      (univ.filter (fun t => H (z t))) id (by obtain ⟨t,ht⟩ := hx; exact ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩)
    have hfirst : First H H z t := by
      refine ⟨(mem_filter.mp ht).2, ?_⟩
      exact fun s hs h => (not_le.mpr hs) (hmin s (mem_filter.mpr ⟨mem_univ _,h⟩))
    rw [no he,sub_zero,sum_eq_single t,yes hfirst]
    · intro j _ hj
      apply no
      intro h
      rcases lt_or_gt_of_ne hj with hl|hr
      · exact hfirst.2 j hl h.1
      · exact h.2 t hr hfirst.1
    · simp

def mass (H : S → Prop) : ℝ := mean fun s => flag (H s)

lemma first_mean (H B : S → Prop) (T : ℕ) :
    mean (fun z : Fin T → S => ∑ t, flag (First H B z t)) =
      mass B * ∑ t, mean (fun z : Fin T → S => flag (Past H z t)) := by
  rw [mean_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [First,flag_and]
  apply mean_split t (fun s => flag (B s)) (fun z => flag (Past H z t))
  intro z z' he
  have hp : Past H z t ↔ Past H z' t := by
    unfold Past
    exact forall_congr' fun s => forall_congr' fun hs => by rw [he s (ne_of_lt hs)]
  rw [hp]

theorem hit_lower (H B : S → Prop) (T : ℕ)
    (hH : 2 ≤ (T:ℝ) * mass H) (hB : mass H ≤ 2 * mass B) :
    1/3 ≤ mean (fun z : Fin T → S => ∑ t, flag (First H B z t)) := by
  let q := mean (fun z : Fin T → S => flag (Never H z))
  let r := ∑ t, mean (fun z : Fin T → S => flag (Past H z t))
  have hq : 0 ≤ q := mean_nn (fun _ => flag_nn _)
  have hr : 0 ≤ r := sum_nonneg (fun _ _ => mean_nn (fun _ => flag_nn _))
  have hrq : (T : ℝ) * q ≤ r := by
    calc
      _ = ∑ _ : Fin T, q := by simp
      _ ≤ r := sum_le_sum (fun _ _ => mean_le
        (fun z => flag_mono (fun h s _ => h s)))
  have hm : 0 ≤ mass H := mean_nn (fun _ => flag_nn _)
  have hrh : mass H * r = 1 - q := by
    change mass H * (∑ t, mean (fun z : Fin T → S => flag (Past H z t))) = _
    rw [← first_mean]
    simp only [first_count, mean_sub, mean_const, q]
  have hq3 : 2 * q ≤ 1 - q := by
    rw [←hrh]
    calc
      _ ≤ ((T : ℝ) * mass H) * q := mul_le_mul_of_nonneg_right hH hq
      _ = mass H * ((T:ℝ) * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrq hm
  rw [first_mean]
  change 1/3 ≤ mass B * r
  linarith [mul_le_mul_of_nonneg_right hB hr]

end Hidden

/-! ## 3. Bucket-preserving transpositions and past histories -/

namespace Hidden

structure Layout (V S A : Type) where
  root : V
  lv : V → ℕ
  src : S → V
  dst : S → A → V
  low : S → ℕ
  high : ∀ s, low s < lv (src s)
  level : ∀ s a, lv (dst s a) = low s
  top : ∀ y, lv y ≤ lv root

abbrev World (V S A : Type) (T : ℕ) := Equiv.Perm V × (S → A) × (Fin T → S)

variable {V S A : Type} {T : ℕ}
namespace Layout
variable (d : Layout V S A)

structure Flip (y : V) where
  p : S → S
  inv : Function.Involutive p
  fixed : ∀ s, d.lv y ≤ d.low s → p s = s
  low : ∀ s, d.low (p s) = d.low s
  src : ∀ s, d.low s < d.lv y → d.src (p s) = Equiv.swap d.root y (d.src s)
  dst : ∀ s a, d.dst (p s) a = d.dst s a

def highHit (i : ℕ) (s : S) := d.src s = d.root ∧ i ≤ d.low s
def exactHit (i : ℕ) (s : S) := d.src s = d.root ∧ i = d.low s

def child (u : S → A) (s : S) := d.dst s (u s)

def fresh (i : ℕ) (u : S → A) (z : Fin T → S) (t : Fin T) : Prop :=
  d.exactHit i (z t) ∧ ∀ j, j < t →
    (d.low (z j) < i ∨ (d.src (z j) ≠ d.root ∧ d.child u (z j) ≠ d.child u (z t)))

def edge (w : World V S A T) (t : Fin T) : Finset V :=
  {w.1 (d.src (w.2.2 t)),w.1 (d.child w.2.1 (w.2.2 t))}

def Good (i : ℕ) (t : Fin T) (w : World V S A T) : Prop :=
  d.fresh i w.2.1 w.2.2 t

def target (w : World V S A T) (t : Fin T) : V := d.child w.2.1 (w.2.2 t)

def Online (a : World V S A T → Fin T → V) : Prop :=
  (∀ w t, a w t ∈ d.edge w t) ∧
  ∀ w w' t, (∀ j, j ≤ t → d.edge w j = d.edge w' j) → a w t = a w' t

lemma fresh_past {i : ℕ} {u : S → A} {z : Fin T → S} {t : Fin T}
    (h : d.fresh i u z t) : First (d.highHit i) (d.exactHit i) z t := by
  refine ⟨h.1,fun j hj hf => ?_⟩
  rcases h.2 j hj with hlt|hne
  · exact (not_le.mpr hlt) hf.2
  · exact hne.1 hf.1

lemma target_lv {i : ℕ} {t : Fin T} {w : World V S A T}
    (h : d.Good i t w) : d.lv (d.target w t) = i := by
  exact (d.level _ _).trans h.1.2.symm

lemma target_ne (w : World V S A T) (t : Fin T) : d.target w t ≠ d.root := by
  intro h
  have hl : d.lv (d.target w t) < d.lv d.root := by
    rw [target,child,d.level]
    exact (d.high _).trans_le (d.top _)
  exact (ne_of_lt hl) (congrArg d.lv h)

variable (p : ∀ y, d.Flip y)

def change (y : V) (t : Fin T) (w : World V S A T) : World V S A T :=
  ((Equiv.swap d.root y).trans w.1, w.2.1 ∘ (p y).p,
    fun j => if j < t then (p y).p (w.2.2 j) else w.2.2 j)

lemma change_twice (y : V) (t : Fin T) :
    Function.Involutive (d.change p y t) := by
  rintro ⟨b,u,z⟩
  simp only [change]
  refine Prod.ext (Equiv.ext fun x => ?_) (Prod.ext (funext fun s => ?_) (funext fun j => ?_))
  · simp
  · simp [Function.comp, (p y).inv _]
  · by_cases hj : j < t <;> simp [hj, (p y).inv _]

lemma changed_target (w : World V S A T) (t : Fin T) :
    d.target (d.change p (d.target w t) t w) t = d.target w t := by
  have h : d.lv (d.target w t) ≤ d.low (w.2.2 t) := (d.level _ _).le
  simp only [target,child,change,lt_self_iff_false,if_false,Function.comp_apply]
  unfold target child at h
  rw [(p _).fixed _ h]

lemma changed_good {i : ℕ} {t : Fin T} {w : World V S A T} (h : d.Good i t w) :
    d.Good i t (d.change p (d.target w t) t w) := by
  let y := d.target w t
  have hy : d.lv y = i := d.target_lv h
  refine ⟨by simpa [change] using h.1, ?_⟩
  intro j hj
  change d.low _ < i ∨ (_ ∧ d.child _ _ ≠ d.target (d.change p (d.target w t) t w) t)
  rw [d.changed_target p]
  simp only [change, hj, if_true,(p _).low]
  rcases lt_or_ge (d.low (w.2.2 j)) i with hlt|hge
  · exact Or.inl hlt
  · have hfix := (p y).fixed (w.2.2 j) (hy ▸ hge)
    have he := (h.2 j hj).resolve_left (not_lt.mpr hge)
    right
    change d.src ((p y).p _) ≠ d.root ∧ d.child (w.2.1 ∘ (p y).p) ((p y).p _) ≠ y
    rw [hfix]
    simp only [child, Function.comp_apply,hfix]
    exact he

lemma same_past {i : ℕ} {t : Fin T} {w : World V S A T} (h : d.Good i t w)
    (j : Fin T) (hj : j ≤ t) :
    d.edge w j = d.edge (d.change p (d.target w t) t w) j := by
  let y := d.target w t
  have hy : d.lv y = i := d.target_lv h
  rcases hj.eq_or_lt with he|hl
  · subst j
    change ({w.1 (d.src (w.2.2 t)), w.1 (d.target w t)} : Finset V) =
      {_, (d.change p (d.target w t) t w).1
         (d.target (d.change p (d.target w t) t w) t)}
    rw [d.changed_target p,h.1.1]
    simp only [change,lt_self_iff_false,if_false,h.1.1,Equiv.trans_apply,
      Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact Finset.pair_comm _ _
  · let s := w.2.2 j
    have hlo : d.lv (d.child w.2.1 s) = d.low s := d.level _ _
    have hroot : d.child w.2.1 s ≠ d.root := d.target_ne w j
    have hsrc : Equiv.swap d.root y (d.src ((p y).p s)) = d.src s := by
      rcases lt_or_ge (d.low s) (d.lv y) with hlt | hge
      · rw [(p y).src _ hlt]
        simp
      · have hne : d.src s ≠ y := fun e => (not_lt_of_ge hge) (e ▸ d.high s)
        have hn := ((h.2 j hl).resolve_left (not_lt_of_ge (hy ▸ hge))).1
        rw [(p y).fixed s hge, Equiv.swap_apply_of_ne_of_ne hn hne]
    have hny : d.child w.2.1 s ≠ y := by
      rcases h.2 j hl with hlt|he
      · intro he
        rw [he,hy] at hlo
        exact (ne_of_lt hlt) hlo.symm
      · exact he.2
    have hdst : Equiv.swap d.root y (d.child (w.2.1 ∘ (p y).p) ((p y).p s)) =
        d.child w.2.1 s := by
      simp only [child,Function.comp_apply,(p y).inv s,(p y).dst]
      exact Equiv.swap_apply_of_ne_of_ne hroot hny
    simp only [edge,change,hl,if_true,Equiv.trans_apply]
    rw [hsrc,hdst]
end Layout
end Hidden

/-! ## 4. Exchange symmetry forces assignments to the distinguished vertex -/

namespace Hidden

variable {V S A : Type} {T : ℕ}
namespace Layout
variable (d : Layout V S A) (p : ∀ y, d.Flip y)

def mate (i : ℕ) (t : Fin T) (w : World V S A T) :=
  if d.Good i t w then d.change p (d.target w t) t w else w

lemma mate_twice (i : ℕ) (t : Fin T) : Function.Involutive (d.mate p i t) := by
  intro w
  by_cases h : d.Good i t w
  · unfold mate
    rw [if_pos h, if_pos (d.changed_good p h), d.changed_target p]
    exact d.change_twice p _ t w
  · simp [mate,h]

def win (a : World V S A T → Fin T → V) (i : ℕ) (t : Fin T) (w : World V S A T) :=
  d.Good i t w ∧ a w t = w.1 d.root

lemma pair_win {a : World V S A T → Fin T → V} (ha : d.Online a)
    (i : ℕ) (t : Fin T) (w : World V S A T) :
    flag (d.win a i t w) + flag (d.win a i t (d.mate p i t w)) =
      flag (d.Good i t w) := by
  by_cases h : d.Good i t w
  · rw [mate,if_pos h]
    have he := ha.2 w _ t (d.same_past p h)
    have hone : a w t = w.1 d.root ∨ a w t = w.1 (d.target w t) := by
      simpa only [edge,h.1.1, mem_insert, mem_singleton,target] using ha.1 w t
    have hne : w.1 (d.target w t) ≠ w.1 d.root :=
      w.1.injective.ne (d.target_ne w t)
    have hs : (d.change p (d.target w t) t w).1 d.root = w.1 (d.target w t) := by
      simp [change]
    simp only [win,h,d.changed_good p h, true_and,←he,hs]
    rcases hone with h1|h2
    · simp [h1,hne.symm,flag]
    · simp [h2,hne,flag]
  · simp [mate,h,win,flag]

variable [Fintype V] [Fintype S] [Fintype A]
include p in
theorem half_win {a : World V S A T → Fin T → V} (ha : d.Online a)
    (i : ℕ) (t : Fin T) :
    2 * mean (fun w => flag (d.win a i t w)) =
    mean (fun w : World V S A T => flag (d.Good i t w)) := by
  let e : Equiv.Perm (World V S A T) := (d.mate_twice p i t).toPerm
  have h := mean_equiv e (fun w => flag (d.win a i t w))
  rw [two_mul,←h]
  calc
    _ = mean (fun w => flag (d.win a i t w)) +
        mean (fun w => flag (d.win a i t (e w))) := by rw [h]
    _ = _ := by
      rw [←mean_add]
      exact mean_congr (d.pair_win p ha i t)

def rootLoad (a : World V S A T → Fin T → V) (w : World V S A T) :=
  ∑ t, flag (a w t = w.1 d.root)

omit [Fintype V] [Fintype S] [Fintype A] in
lemma wins_le (a : World V S A T → Fin T → V) (D : ℕ) (w : World V S A T) :
    ∑ i ∈ range D, ∑ t, flag (d.win a i t w) ≤ d.rootLoad a w := by
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  by_cases hh : d.low (w.2.2 t) ∈ range D
  · rw [sum_eq_single_of_mem (d.low (w.2.2 t)) hh]
    · exact flag_mono And.right
    · exact fun j _ hj => no (fun he => hj he.1.1.2)
  · have hzero : ∑ i ∈ range D, flag (d.win a i t w) = 0 :=
      sum_eq_zero fun i hi => no (fun he => hh (he.1.1.2 ▸ hi))
    rw [hzero]; exact flag_nn _

include p in
theorem root_lower {a : World V S A T → Fin T → V} (ha : d.Online a)
    (D : ℕ) (hfresh : ∀ i ∈ range D,
        1/4 ≤ mean (fun w : World V S A T => ∑ t, flag (d.Good i t w))) :
    (D:ℝ) / 8 ≤ mean (d.rootLoad a) := by
  calc
    _ = ∑ _ ∈ range D, (1:ℝ)/8 := by simp; ring
    _ ≤ ∑ i ∈ range D, mean (fun w => ∑ t, flag (d.win a i t w)) := by
      refine sum_le_sum fun i hi => ?_
      have hf := hfresh i hi
      rw [mean_sum] at hf ⊢
      have hh : 2 * ∑ t, mean (fun w => flag (d.win a i t w)) =
          ∑ t, mean (fun w : World V S A T => flag (d.Good i t w)) := by
        rw [mul_sum]
        exact sum_congr rfl fun t _ => d.half_win p ha i t
      linarith
    _ ≤ _ := by
      rw [←mean_sum]
      exact mean_le (d.wins_le a D)
end Layout
end Hidden

/-! ## 5. The probability cost of prior interference -/

namespace Hidden
namespace Layout
variable {V S A : Type} {T : ℕ} (d : Layout V S A)
def collision (i : ℕ) (u : S → A) (s r : S) : Prop :=
  d.exactHit i s ∧ d.src r ≠ d.root ∧ d.child u r = d.child u s

lemma comparison (i : ℕ) (u : S → A) (z : Fin T → S) (t : Fin T) :
    flag (First (d.highHit i) (d.exactHit i) z t) ≤
      flag (d.fresh i u z t) + ∑ j, flag (j < t ∧ d.collision i u (z t) (z j)) := by
  by_cases h : First (d.highHit i) (d.exactHit i) z t
  · by_cases hnew : d.fresh i u z t
    · rw [yes h,yes hnew]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => flag_nn _)
    · have hex : ∃ j, j < t ∧ d.collision i u (z t) (z j) := by
        by_contra hn
        refine hnew ⟨h.1,fun j hj => ?_⟩
        by_cases hlt : d.low (z j) < i
        · exact Or.inl hlt
        have hnroot : d.src (z j) ≠ d.root := fun he => h.2 j hj ⟨he,le_of_not_gt hlt⟩
        exact Or.inr ⟨hnroot,fun e => hn ⟨j,hj,h.1,hnroot,e⟩⟩
      rw [no hnew,zero_add]
      exact (flag_mono fun _ => hex).trans (flag_exists_all _)
  · rw [no h]
    exact add_nonneg (flag_nn _) (sum_nonneg fun _ _ => flag_nn _)

variable [Fintype V] [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

def incoming (y : V) : ℝ :=
  mean fun r => mean fun a => flag (d.src r ≠ d.root ∧ d.dst r a = y)

omit [Fintype V] [Nonempty S] in
lemma risk (i : ℕ) (s r : S) :
    mean (fun u => flag (d.collision i u s r)) =
      flag (d.exactHit i s) * mean (fun a => mean (fun b =>
        flag (d.src r ≠ d.root ∧ d.dst r b = d.dst s a))) := by
  by_cases h : d.exactHit i s
  · by_cases he : s = r
    · subst r
      simp [collision,h.1,flag]
    · rw [yes h,one_mul]
      have hw := mean_two s r he (fun a b =>
        flag (d.src r ≠ d.root ∧ d.dst r b = d.dst s a))
      simpa only [collision,h,true_and,child] using hw
  · simp [collision,h,flag]

omit [Fintype V] [Nonempty S] in
lemma risk_mean (i : ℕ) (c : ℝ)
    (hinc : ∀ y, d.lv y = i → d.incoming y ≤ c) :
    mean (fun u => mean (fun s => mean (fun r => flag (d.collision i u s r)))) ≤
      mass (d.exactHit i) * c := by
  rw [mean_comm (fun u s => mean fun r => flag (d.collision i u s r))]
  unfold mass
  rw [←mean_smul']
  apply mean_le
  intro s
  rw [mean_comm (fun u r => flag (d.collision i u s r))]
  simp only [d.risk i,mean_smul]
  by_cases he : d.exactHit i s
  · rw [mean_comm (fun r a => mean fun b =>
      flag (d.src r ≠ d.root ∧ d.dst r b = d.dst s a))]
    refine mul_le_mul_of_nonneg_left ?_ (flag_nn _)
    have h := mean_le (fun a => hinc (d.dst s a) ((d.level _ _).trans he.2.symm))
    simpa only [mean_const,incoming] using h
  · simp [no he]

def riskAt (i : ℕ) (t j : Fin T) (w : World V S A T) : ℝ :=
   flag (j < t ∧ d.collision i w.2.1 (w.2.2 t) (w.2.2 j))

lemma risk_at_bound (i : ℕ) (t j : Fin T) (c : ℝ)
    (hinc : ∀ y, d.lv y = i → d.incoming y ≤ c)
    (hb : mass (d.exactHit i) * c ≤ 1/(16*(T:ℝ)^2)) :
    mean (d.riskAt i t j) ≤ 1/(16*(T:ℝ)^2) := by
  by_cases h : j < t
  · unfold riskAt
    simp only [mean_pair,mean_const,h,true_and]
    have he : ∀ u : S → A,
        mean (fun z : Fin T → S => flag (d.collision i u (z t) (z j))) =
        mean (fun s => mean fun r => flag (d.collision i u s r)) :=
      fun u => mean_two t j (ne_of_gt h) (fun s r => flag (d.collision i u s r))
    simp only [he]
    exact (d.risk_mean i c hinc).trans hb
  · unfold riskAt
    simp only [h,false_and,no (not_false),mean_const]
    positivity

theorem clean_lower (i : ℕ) (T : ℕ) (hT : 0 < T)
    (hH : 2 ≤ (T:ℝ) * mass (d.highHit i))
    (hB : mass (d.highHit i) ≤ 2 * mass (d.exactHit i))
    (c : ℝ) (hinc : ∀ y, d.lv y = i → d.incoming y ≤ c)
    (hb : mass (d.exactHit i) * c ≤ 1/(16*(T:ℝ)^2)) :
    1/4 ≤ mean (fun w : World V S A T => ∑ t, flag (d.Good i t w)) := by
  let e := fun w : World V S A T => ∑ t, flag (First (d.highHit i) (d.exactHit i) w.2.2 t)
  have lo : 1/3 ≤ mean e := by
    unfold e
    simp only [mean_pair,mean_const]
    exact hit_lower _ _ T hH hB
  have hbnd : mean e ≤ mean (fun w : World V S A T => ∑ t, flag (d.Good i t w)) +
      mean (fun w : World V S A T => ∑ t, ∑ j, d.riskAt i t j w) := by
    rw [←mean_add]
    refine mean_le fun w => ?_
    rw [←sum_add_distrib]
    exact sum_le_sum (fun t _ => d.comparison i w.2.1 w.2.2 t)
  have hi : mean (fun w : World V S A T => ∑ t, ∑ j, d.riskAt i t j w) ≤ 1/16 := by
    simp only [mean_sum]
    calc
      _ ≤ ∑ _t : Fin T, ∑ _j : Fin T, (1:ℝ)/(16*(T:ℝ)^2) :=
        sum_le_sum fun t _ => sum_le_sum fun j _ => d.risk_at_bound i t j c hinc hb
      _ = _ := by
        simp
        field_simp
  linarith

theorem root_bound (p : ∀ y, d.Flip y)
    {a : World V S A T → Fin T → V} (ha : d.Online a)
    (D : ℕ) (hT : 0 < T)
    (hH : ∀ i ∈ range D, 2 ≤ (T:ℝ) * mass (d.highHit i))
    (hB : ∀ i ∈ range D, mass (d.highHit i) ≤ 2 * mass (d.exactHit i))
    (c : ℕ → ℝ) (hinc : ∀ i ∈ range D, ∀ y, d.lv y = i → d.incoming y ≤ c i)
    (hb : ∀ i ∈ range D, mass (d.exactHit i) * c i ≤ 1/(16*(T:ℝ)^2)) :
    (D:ℝ) / 8 ≤ mean (d.rootLoad a) :=
  d.root_lower p ha D fun i hi =>
    d.clean_lower i T hT (hH i hi) (hB i hi) (c i) (hinc i hi) (hb i hi)
end Layout
end Hidden

/-! ## 6. Joint occurrence of a prescribed set of different arcs -/

namespace Hidden
variable {V S A I : Type} [Fintype I] [Fintype S] [Fintype A]
  [Nonempty S] [Nonempty A] {T : ℕ}

lemma flag_all (P : I → Prop) :
    flag (∀ i, P i) = ∏ i, flag (P i) := by
  simp only [flag,prod_ite_zero]
  simp

lemma mean_all_distinct {J : Type} [Fintype J] [DecidableEq J]
    (r : I → J) (hinj : Function.Injective r) (P : I → A → Prop) :
    mean (fun z : J → A => flag (∀ i, P i (z (r i)))) =
      ∏ i, mean (fun a => flag (P i a)) := by
  simp only [flag_all]
  exact mean_distinct_prod univ r (fun i a => flag (P i a)) hinj.injOn

lemma scheduled (r : I → Fin T) (hinj : Function.Injective r) (s : I → S) :
    mean (fun z : Fin T → S => flag (∀ i, z (r i) = s i)) =
      (1 / (Fintype.card S:ℝ)) ^ Fintype.card I := by
  rw [mean_all_distinct r hinj (fun i k => k = s i)]
  simp only [mean_eq, prod_const,card_univ]

namespace Layout
variable (d : Layout V S A)
def arc (u : S → A) (s : S) : V × V := (d.src s, d.child u s)
def sample (z : Fin T → S) (u : S → A) : Finset (V × V) :=
  univ.image (fun t => d.arc u (z t))

def SlotMap (slot : V × V → S) : Prop :=
  ∀ s a, slot (d.src s, d.dst s a) = s

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] in
lemma simple {slot : V × V → S} (h : d.SlotMap slot) (u : S → A) :
    Function.Injective (d.arc u) :=
  Function.LeftInverse.injective (g := slot) (fun s => h s (u s))

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] in
lemma downward {e : V × V} {u : S → A} {z : Fin T → S} (h : e ∈ d.sample z u) :
    d.lv e.2 < d.lv e.1 := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp h
  simp only [arc,child,d.level]
  exact d.high _

variable (slot : V × V → S)
def chance (e : V × V) :=
  mean fun a => flag ((d.src (slot e), d.dst (slot e) a) = e)
def weight (T : ℕ) (e : V × V) :=
  ((T : ℝ) / Fintype.card S) * d.chance slot e
omit [Nonempty A] in
lemma weight_nn (T : ℕ) (e : V × V) : 0 ≤ d.weight slot T e :=
  mul_nonneg (by positivity) (mean_nn (fun _ => flag_nn _))

def Witness (f : I → V × V) (r : I → Fin T) (w : (S → A) × (Fin T → S)) : Prop :=
  ∀ i, d.arc w.1 (w.2 (r i)) = f i

lemma witness_bound (hs : d.SlotMap slot) {f : I → V × V} (hf : Function.Injective f)
    (r : I → Fin T) :
    mean (fun w => flag (d.Witness f r w)) ≤
      (1/(Fintype.card S:ℝ))^Fintype.card I * ∏ i, d.chance slot (f i) := by
  by_cases hw : ∃ w, d.Witness f r w
  · obtain ⟨w0,h0⟩ := hw
    have hz : Function.Injective r := by
      intro i j he
      apply hf
      rw [←h0 i,←h0 j,he]
    have hi : Function.Injective (slot ∘ f) := by
      intro i j he
      have hs0 : ∀ k, slot (f k) = w0.2 (r k) := by
        intro k
        rw [←h0 k]
        exact hs _ _
      apply hf
      simp only [Function.comp_apply,hs0] at he
      rw [←h0 i,←h0 j,he]
    let P := fun i a => (d.src (slot (f i)), d.dst (slot (f i)) a) = f i
    calc
      _ ≤ mean (fun w : (S → A) × (Fin T → S) =>
          flag (∀ i, w.2 (r i) = slot (f i)) *
          flag (∀ i, P i (w.1 ((slot ∘ f) i)))) := by
        apply mean_le
        intro w
        rw [←flag_and]
        apply flag_mono
        intro h
        have hslot : ∀ i, slot (f i) = w.2 (r i) := by
          intro i
          rw [←h i]
          exact hs _ _
        refine ⟨fun i => (hslot i).symm,fun i => ?_⟩
        simp only [P,Function.comp_apply,hslot]
        exact h i
      _ = _ := by
        rw [mean_pair]
        simp only [mean_smul',scheduled r hz,mean_smul]
        rw [mean_all_distinct _ hi P]
        rfl
  · have hnone : ∀ w, ¬d.Witness f r w := fun w h => hw ⟨w,h⟩
    simp only [no (hnone _),mean_const]
    exact mul_nonneg (by positivity) (prod_nonneg (fun _ _ => mean_nn fun _ => flag_nn _))

theorem joint (hs : d.SlotMap slot) {f : I → V × V} (hf : Function.Injective f) (T : ℕ) :
    mean (fun w : (S → A) × (Fin T → S) =>
      flag (∀ i, f i ∈ d.sample w.2 w.1)) ≤
    ∏ i, d.weight slot T (f i) := by
  calc
    _ ≤ mean (fun w : (S → A) × (Fin T → S) =>
        ∑ r : I → Fin T, flag (d.Witness f r w)) := by
      apply mean_le
      intro w
      refine (flag_mono ?_).trans (flag_exists_all fun r => d.Witness f r w)
      intro h
      have he : ∀ i, ∃ t, d.arc w.1 (w.2 t) = f i := by
        intro i
        obtain ⟨t,_,ht⟩ := mem_image.mp (h i)
        exact ⟨t,ht⟩
      exact ⟨_,Classical.skolem.mp he |>.choose_spec⟩
    _ ≤ ∑ _r : I → Fin T, (1 / (Fintype.card S:ℝ))^Fintype.card I *
          ∏ i, d.chance slot (f i) := by
      rw [mean_sum]
      exact sum_le_sum fun r _ => d.witness_bound slot hs hf r
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,weight,prod_mul_distrib,prod_const]
      rw [← mul_assoc, ←mul_pow, mul_one_div]
end Layout
end Hidden

/-! ## 7. Extra witnesses in the high-indegree remainder -/

namespace Hidden
variable {V I : Type} [Fintype I]

def incomingEdges (F : Finset (V × V)) (y : V) : Finset (V × V) :=
  F.filter (fun e => e.2 = y)
def heavy (F : Finset (V × V)) : Finset (V × V) :=
  F.filter (fun e => 4 ≤ (incomingEdges F e.2).card)
def fiber (f : I → V × V) (y : V) : Finset I :=
  univ.filter (fun i => (f i).2 = y)
def sparse (f : I → V × V) : Prop := ∀ y, (fiber f y).card ≤ 2

lemma witnesses_aux (F : Finset (V × V)) {f : I → V × V}
    (hs : sparse f) (h : ∀ i, f i ∈ heavy F) (s : Finset I) :
    ∃ g : I → V × V, Set.InjOn g s ∧ (∀ i ∈ s, g i ∈ F ∧ (g i).2 = (f i).2) ∧
      ∀ i ∈ s, ∀ j, g i ≠ f j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,hgF,hgn⟩ := ih
    let y := (f i).2
    let R := (fiber f y).image f ∪ ((fiber f y).erase i).image g
    have hiy : i ∈ fiber f y := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hR : R.card ≤ 3 := by
      have h₁ := hs y
      have h₂ := card_erase_of_mem hiy
      have hh := card_union_le ((fiber f y).image f) (((fiber f y).erase i).image g)
      have haveh : R.card ≤ (fiber f y).card + ((fiber f y).erase i).card :=
        hh.trans (Nat.add_le_add card_image_le card_image_le)
      omega
    have hbig : 4 ≤ (incomingEdges F y).card := (mem_filter.mp (h i)).2
    have hnot : ¬incomingEdges F y ⊆ R := fun incl =>
      (by have haveH := card_le_card incl; omega)
    obtain ⟨b,hb,hbR⟩ := not_subset.mp hnot
    have hb' := mem_filter.mp hb
    have hf' : ∀ j, b ≠ f j := by
      intro j he
      apply hbR
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,
        (congrArg Prod.snd he).symm.trans hb'.2⟩,he.symm⟩)
    have hg' : ∀ j ∈ s, b ≠ g j := by
      intro j hj he
      apply hbR
      refine mem_union_right _ (mem_image.mpr ⟨j,mem_erase.mpr ⟨?_,?_⟩,he.symm⟩)
      · exact fun e => hi (e ▸ hj)
      · refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [← (hgF j hj).2,←he]
        exact hb'.2
    let k := fun j => if j = i then b else g j
    have ke : ∀ j ∈ s, k j = g j := fun j hj => if_neg (fun (e : j = i) => hi (e ▸ hj))
    have ki : k i = b := if_pos rfl
    refine ⟨k, ?_, ?_, ?_⟩
    · intro u hu v hv hk
      rcases mem_insert.mp hu with e₁|hu₁ <;> rcases mem_insert.mp hv with e₂|hv₁
      · exact e₁.trans e₂.symm
      · rw [e₁,ki,ke v hv₁] at hk; exact False.elim (hg' _ hv₁ hk)
      · rw [e₂,ki,ke u hu₁] at hk; exact False.elim (hg' _ hu₁ hk.symm)
      · exact hg hu₁ hv₁ ((ke _ hu₁).symm.trans (hk.trans (ke _ hv₁)))
    · intro j hj
      rcases mem_insert.mp hj with he|hj
      · rw [he,ki]; exact hb'
      · rw [ke j hj]; exact hgF j hj
    · intro j hj
      rcases mem_insert.mp hj with he|hj
      · rw [he,ki]; exact hf'
      · rw [ke j hj]; exact hgn j hj

def extend (f : I → V × V) (x : I → V) : I ⊕ I → V × V :=
  Sum.elim f (fun i => (x i,(f i).2))

lemma extra_parents (F : Finset (V × V)) {f : I → V × V}
    (hi : Function.Injective f) (hs : sparse f) (h : ∀ i, f i ∈ heavy F) :
    ∃ x : I → V, Function.Injective (extend f x) ∧ ∀ j, extend f x j ∈ F := by
  obtain ⟨g,hg,hgF,hgn⟩ := witnesses_aux F hs h univ
  let x := fun i => (g i).1
  have hl (i) : extend f x (Sum.inl i) = f i := rfl
  have hr (i) : extend f x (Sum.inr i) = g i :=
    Prod.ext rfl (hgF i (mem_univ _)).2.symm
  refine ⟨x,?_,?_⟩
  · rintro (i|i) (j|j) he <;> simp only [hl,hr] at he
    · exact congrArg Sum.inl (hi he)
    · exact False.elim (hgn j (mem_univ _) i he.symm)
    · exact False.elim (hgn i (mem_univ _) j he)
    · exact congrArg Sum.inr (hg (mem_univ _) (mem_univ _) he)
  · rintro (i|i)
    · exact (mem_filter.mp (h i)).1
    · rw [hr]
      exact (hgF i (mem_univ _)).1

namespace Layout
variable {S A : Type} [Fintype S] [Fintype A] [Fintype V]
  [Nonempty S] [Nonempty A] (d : Layout V S A) (slot : V × V → S)

def charge (T : ℕ) (e : V × V) : ℝ :=
  d.weight slot T e * ∑ x, d.weight slot T (x,e.2)

theorem heavy_joint (hp : d.SlotMap slot) {f : I → V × V}
    (hi : Function.Injective f) (hs : sparse f) (T : ℕ) :
    mean (fun w : (S → A) × (Fin T → S) =>
      flag (∀ i, f i ∈ heavy (d.sample w.2 w.1))) ≤
    ∏ i, d.charge slot T (f i) := by
  let P := fun (w : (S → A) × (Fin T → S)) x =>
    Function.Injective (extend f x) ∧ ∀ j, extend f x j ∈ d.sample w.2 w.1
  calc
    _ ≤ mean (fun w => ∑ x, flag (P w x)) := by
      apply mean_le
      intro w
      exact (flag_mono (extra_parents _ hi hs)).trans (flag_exists_all (P w))
    _ ≤ ∑ x, ∏ j, d.weight slot T (extend f x j) := by
      rw [mean_sum]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : Function.Injective (extend f x)
      · simpa only [P,hx,true_and] using d.joint slot hp hx T
      · simp only [P,hx,false_and,no not_false,mean_const]
        exact prod_nonneg (fun _ _ => d.weight_nn slot T _)
    _ = _ := by
      simp only [charge,Fintype.prod_sum_type,extend,Sum.elim_inl,Sum.elim_inr,
        ←mul_sum,prod_mul_distrib]
      rw [Fintype.prod_sum (fun i x => d.weight slot T (x,(f i).2))]
end Layout
end Hidden

/-! ## 8. Path expansion and the sum of closed-walk weights -/

namespace Hidden
variable {V : Type} {k : ℕ}

def link (u : Fin k → V) (y : V) (i : Fin k) : V :=
  if h : i.val + 1 < k then u ⟨i.val+1,h⟩ else y

def cons (x : V) (u : Fin k → V) : Fin (k+1) → V :=
  Fin.cons (α := fun _ => V) x u

@[simp] lemma cz (x : V) (u : Fin k → V) : cons x u 0 = x := by simp [cons]
@[simp] lemma cs (x : V) (u : Fin k → V) (i : Fin k) : cons x u i.succ = u i := by
  simp [cons]

lemma prod_succ (f : Fin (k+1) → ℝ) :
    (∏ i, f i) = f 0 * ∏ j : Fin k, f j.succ := by
  have h : (univ : Finset (Fin (k+1))) = insert 0 (univ.image Fin.succ) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [h,prod_insert,prod_image (Fin.succ_injective _).injOn]
  simp

lemma sum_cons [Fintype V] (f : (Fin (k+1) → V) → ℝ) :
    (∑ u, f u) = ∑ x, ∑ u : Fin k → V, f (cons x u) := by
  rw [← (Fin.consEquiv (n:=k) (fun _ => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

variable (K : V → V → ℝ)
def path (y : V) (u : Fin k → V) : ℝ := ∏ i, K (u i) (link u y i)

lemma path_cons (x y : V) (u : Fin (k+1) → V) :
    path K y (cons x u) = K x (u 0) * path K y u := by
  have hz : link (cons x u) y 0 = u 0 := by
    simp only [link, Fin.val_zero, zero_add, dif_pos (show 1 < k+1+1 by omega)]
    exact cs x u 0
  have hs (i : Fin (k+1)) : link (cons x u) y i.succ = link u y i := by
    by_cases h : i.val+1 < k+1
    · simp only [link, Fin.val_succ, dif_pos (Nat.succ_lt_succ h), dif_pos h]
      exact cs x u ⟨i.val+1,h⟩
    · simp only [link, Fin.val_succ,dif_neg (not_lt.mpr (by omega : k+1+1 ≤ i.val+1+1)),
        dif_neg h]
  unfold path
  rw [prod_succ]
  simp only [cz,hz,cs,hs]

variable [Fintype V]
def step : ℕ → V → V → ℝ
  | 0 => K
  | j+1 => fun x y => ∑ z, K x z * step j z y

lemma step_path (k : ℕ) (x y : V) :
    step K k x y = ∑ u : Fin k → V, path K y (cons x u) := by
  induction k generalizing x with
  | zero =>
    simp [step,path,link]
  | succ k ih =>
    rw [step,sum_cons]
    simp only [path_cons,cz,ih,mul_sum]

def sqnorm (A : V → V → ℝ) := ∑ x, ∑ y, (A x y)^2
lemma sqnorm_nn : 0 ≤ sqnorm K :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma step_bound (h : sqnorm K ≤ (1/2:ℝ)^2) (k : ℕ) :
    sqnorm (step K k) ≤ ((1/2:ℝ)^(k+1))^2 := by
  induction k with
  | zero => simpa [step] using h
  | succ k ih =>
    calc
      _ ≤ ∑ x, ∑ y, (∑ z, (K x z)^2) * ∑ z, (step K k z y)^2 := by
        unfold sqnorm
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        rw [step]
        exact sum_mul_sq_le_sq_mul_sq _ _ _
      _ = sqnorm K * sqnorm (step K k) := by
        simp only [←mul_sum,←sum_mul,sqnorm]
        rw [sum_comm (f:=fun y z => (step K k z y)^2)]
      _ ≤ (1/2:ℝ)^2 * ((1/2:ℝ)^(k+1))^2 :=
        mul_le_mul h ih (sqnorm_nn _) (sq_nonneg _)
      _ = _ := by rw [pow_succ (1/2:ℝ) (k+1), mul_pow, mul_comm]

theorem trace_bound (h : sqnorm K ≤ (1/2:ℝ)^2) (k : ℕ) :
    (∑ u : Fin (k+2) → V, path K (u 0) u) ≤ (1/2:ℝ)^(k+2) := by
  rw [sum_cons]
  simp only [cz, ←step_path]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
    (fun a => K a.1 a.2) (fun a => step K k a.2 a.1)
  simp only [Fintype.sum_prod_type] at hcs
  rw [sum_comm (f := fun x y => (step K k y x)^2)] at hcs
  have hb : (∑ x, step K (k+1) x x)^2 ≤ ((1/2:ℝ)^(k+2))^2 := by
    simp only [step]
    refine hcs.trans ?_
    calc
      _ ≤ (1/2:ℝ)^2 * ((1/2:ℝ)^(k+1))^2 :=
        mul_le_mul h (step_bound K h k) (sqnorm_nn _) (sq_nonneg _)
      _ = _ := by rw [pow_succ (1/2:ℝ) (k+1), mul_pow, mul_comm]
  exact le_of_sq_le_sq hb (by positivity)

lemma geom_bound (n : ℕ) :
    ∑ k ∈ range n, (1/2:ℝ)^(k+2) ≤ 1 := by
  have he : ∑ k ∈ range n, (1/2:ℝ)^(k+2) = 1/2 - (1/2:ℝ)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ (1/2:ℝ) (n+1)]
      ring
  rw [he]
  linarith [show 0 ≤ (1/2:ℝ)^(n+1) by positivity]

end Hidden

/-! ## 9. Expected number of circuit certificates -/

namespace Hidden
variable {V : Type} {k : ℕ}

def canon (l : V → ℕ) (x y : V) : V × V :=
  if l y < l x then (x,y) else (y,x)

def circuit (l : V → ℕ) (u : Fin (k+1) → V) (i : Fin (k+1)) : V × V :=
  canon l (u i) (link u (u 0) i)

def present (l : V → ℕ) (F : Finset (V × V)) (u : Fin (k+1) → V) : Prop :=
  Function.Injective (circuit l u) ∧ sparse (circuit l u) ∧ ∀ i, circuit l u i ∈ F

variable [Fintype V]
def cycles (l : V → ℕ) (F : Finset (V × V)) : ℝ :=
  ∑ k ∈ range (Fintype.card V), ∑ u : Fin (k+2) → V, flag (present l F u)

lemma cycles_nn (l : V → ℕ) (F : Finset (V × V)) : 0 ≤ cycles l F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _

omit [Fintype V] in
lemma present_mono (l : V → ℕ) {F G : Finset (V × V)} (h : F ⊆ G)
    (u : Fin (k+1) → V) (hp : present l F u) : present l G u :=
  ⟨hp.1,hp.2.1,fun i => h (hp.2.2 i)⟩

lemma cycles_mono (l : V → ℕ) {F G : Finset (V × V)} (h : F ⊆ G) :
    cycles l F ≤ cycles l G :=
  sum_le_sum fun _ _ => sum_le_sum fun u _ => flag_mono (present_mono l h u)

lemma cycles_loss (l : V → ℕ) {F G : Finset (V × V)} (h : F ⊆ G)
    (hk : k < Fintype.card V) (u : Fin (k+2) → V)
    (hp : present l G u) (hd : ¬present l F u) : cycles l F + 1 ≤ cycles l G := by
  let f := fun (m : ℕ) (v : Fin (m+2) → V) => flag (present l G v) - flag (present l F v)
  have hn (m : ℕ) (v : Fin (m+2) → V) : 0 ≤ f m v :=
    sub_nonneg.mpr (flag_mono (present_mono l h v))
  have hb : 1 ≤ cycles l G - cycles l F := by
    simp only [cycles,←sum_sub_distrib]
    calc
      (1:ℝ) = f k u := by simp only [f,yes hp,no hd,sub_zero]
      _ ≤ ∑ v, f k v := single_le_sum (f:=f k) (fun v _ => hn _ v) (mem_univ _)
      _ ≤ ∑ m ∈ range (Fintype.card V), ∑ v, f m v :=
        single_le_sum (f:=fun m => ∑ v, f m v)
          (fun m _ => sum_nonneg fun v _ => hn m v) (mem_range.mpr hk)
  linarith

namespace Layout
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  (d : Layout V S A) (slot : V × V → S)

def kernel (T : ℕ) (x y : V) := d.charge slot T (canon d.lv x y)

omit [Nonempty A] in
lemma kernel_nn (T : ℕ) (x y : V) : 0 ≤ d.kernel slot T x y :=
  mul_nonneg (d.weight_nn slot T _) (sum_nonneg fun _ _ => d.weight_nn slot T _)

lemma cycle_probability (hp : d.SlotMap slot) (T : ℕ) (u : Fin (k+1) → V) :
    mean (fun w : (S → A) × (Fin T → S) =>
      flag (present d.lv (heavy (d.sample w.2 w.1)) u)) ≤
    path (d.kernel slot T) (u 0) u := by
  by_cases h : Function.Injective (circuit d.lv u) ∧ sparse (circuit d.lv u)
  · exact (mean_le (fun _ => flag_mono (fun p => p.2.2))).trans
      (d.heavy_joint slot hp h.1 h.2 T)
  · have hn : ∀ F, ¬present d.lv F u := fun _ hh => h ⟨hh.1,hh.2.1⟩
    simp only [no (hn _),mean_const]
    exact prod_nonneg (fun _ _ => d.kernel_nn slot T _ _)

theorem expected_cycles (hp : d.SlotMap slot) (T : ℕ)
    (hk : sqnorm (d.kernel slot T) ≤ (1/2:ℝ)^2) :
    mean (fun w : (S → A) × (Fin T → S) =>
      cycles d.lv (heavy (d.sample w.2 w.1))) ≤ 1 := by
  simp only [cycles,mean_sum]
  refine le_trans ?_ (geom_bound (Fintype.card V))
  refine sum_le_sum fun k _ => le_trans ?_ (trace_bound _ hk k)
  exact sum_le_sum fun u _ => d.cycle_probability slot hp T u
end Layout
end Hidden

/-! ## 10. A longest-path certificate for a graph without leaves -/

namespace Hidden
variable {V : Type} {k : ℕ}

def turn (i : Fin (k+1)) : Fin (k+1) :=
  if h : i.val+1 < k+1 then ⟨i.val+1,h⟩ else 0

lemma link_turn (u : Fin (k+1) → V) (i : Fin (k+1)) :
    link u (u 0) i = u (turn i) := by
  unfold link turn
  split <;> rfl

lemma turn_inj : Function.Injective (turn (k:=k)) := by
  intro i j h
  unfold turn at h
  split at h <;> split at h <;> apply Fin.ext <;> simp only [Fin.ext_iff,
    Fin.val_zero] at h <;> omega

lemma turn_no_return (i j : Fin (k+3)) (h : i = turn j) (g : turn i = j) : False := by
  unfold turn at h g
  split at h <;> split at g <;> simp only [Fin.ext_iff,Fin.val_zero] at h g <;> omega

lemma circuit_inj (l : V → ℕ) (u : Fin (k+3) → V) (hu : Function.Injective u) :
    Function.Injective (circuit l u) := by
  intro i j he
  simp only [circuit,link_turn,canon] at he
  split at he <;> split at he <;> simp only [Prod.mk.injEq] at he
  · exact hu he.1
  · exact False.elim (turn_no_return i j (hu he.1) (hu he.2))
  · exact False.elim (turn_no_return i j (hu he.2) (hu he.1))
  · exact hu he.2

lemma circuit_sparse (l : V → ℕ) (u : Fin (k+1) → V) (hu : Function.Injective u) :
    sparse (circuit l u) := by
  intro y
  let U := univ.filter fun i => u i = y
  let W := univ.filter fun i => u (turn i) = y
  have hU : U.card ≤ 1 := card_le_one.mpr fun _ a _ b =>
    hu ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  have hW : W.card ≤ 1 := card_le_one.mpr fun _ a _ b =>
    turn_inj (hu ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm))
  have sub : fiber (circuit l u) y ⊆ U ∪ W := by
    intro i hi
    have he := (mem_filter.mp hi).2
    simp only [circuit,link_turn,canon] at he
    split at he
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  exact (card_le_card sub).trans ((card_union_le U W).trans (Nat.add_le_add hU hW))

def chain (l : V → ℕ) (F : Finset (V × V)) (n : ℕ) (f : ℕ → V) : Prop :=
  (∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) ∧
  (∀ i < n, canon l (f i) (f (i+1)) ∈ F)

variable [Fintype V]
lemma chain_bound (l : V → ℕ) (F : Finset (V × V)) (n : ℕ) (f : ℕ → V)
    (hf : chain l F n f) : n < Fintype.card V := by
  have h : Function.Injective (fun j : Fin (n+1) => f j.val) :=
    fun i j he => Fin.ext (hf.1 _ (by omega) _ (by omega) he)
  simpa using Fintype.card_le_of_injective _ h

omit [Fintype V] in
lemma chain_prepend {l : V → ℕ} {F : Finset (V × V)} {n : ℕ} {f : ℕ → V}
    (hf : chain l F n f) (y : V) (he : canon l y (f 0) ∈ F)
    (hne : ∀ j ≤ n, y ≠ f j) :
    ∃ g, chain l F (n+1) g := by
  let g := fun j => if j = 0 then y else f (j-1)
  have hz : g 0 = y := by simp [g]
  have hg (j : ℕ) : g (j+1) = f j := by simp [g]
  refine ⟨g,?_,?_⟩
  · rintro (_|i) hi (_|j) hj e
    · rfl
    · rw [hz,hg] at e; exact False.elim (hne j (by omega) e)
    · rw [hg,hz] at e; exact False.elim (hne i (by omega) e.symm)
    · rw [hg,hg] at e
      exact congrArg Nat.succ (hf.1 i (by omega) j (by omega) e)
  · rintro (_|i) hi
    · rw [hz,hg]; exact he
    · rw [hg,hg]; exact hf.2 i (by omega)

lemma cycle_exists (l : V → ℕ) (F : Finset (V × V))
    (hne : ∀ x, canon l x x ∉ F)
    (h₁ : ∃ f, chain l F 1 f)
    (h₂ : ∀ x y, canon l x y ∈ F → ∃ z, z ≠ y ∧ canon l z x ∈ F ∧ canon l x z ∈ F) :
    ∃ k < Fintype.card V, ∃ u : Fin (k+2) → V, present l F u := by
  let good := fun n => ∃ f, chain l F n f
  let R := (range (Fintype.card V)).filter good
  have hin (j : ℕ) (h : good j) : j ∈ R := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
    obtain ⟨f,hf⟩ := h
    exact chain_bound l F j f hf
  obtain ⟨n,hn,hmax⟩ := exists_max_image R id ⟨1,hin 1 h₁⟩
  have hn₁ : 1 ≤ n := hmax _ (hin 1 h₁)
  have hn' := mem_range.mp (mem_filter.mp hn).1
  obtain ⟨f,hf⟩ := (mem_filter.mp hn).2
  obtain ⟨z,hz,he,hr⟩ := h₂ _ _ (hf.2 0 hn₁)
  have hz' : ∃ j ≤ n, z = f j := by
    by_contra! h
    have larger : n+1 ≤ n := hmax _ (hin _ (chain_prepend hf z he h))
    omega
  obtain ⟨j,hj,rfl⟩ := hz'
  by_cases hj0 : j = 0
  · subst j
    have hself : canon l (f 0) (f 0) ∈ F := he
    exact False.elim (hne _ hself)
  have hj1 : j ≠ 1 := fun e => hz (by rw [e])
  obtain ⟨m,hm⟩ : ∃ m, j=m+2 := ⟨j-2,by omega⟩
  subst j
  let u := fun i : Fin (m+3) => f i.val
  have hu : Function.Injective u := fun i j e => Fin.ext (hf.1 _ (by omega) _ (by omega) e)
  refine ⟨m+1,by omega,u,circuit_inj l u hu,circuit_sparse l u hu,?_⟩
  intro i
  simp only [circuit,link,u]
  split
  · exact hf.2 i.val (by omega)
  · have hi : i.val = m+2 := by omega
    rw [hi]
    exact he

end Hidden

/-! ## 11. Deterministic orientation by removing leaves and circuits -/

namespace Hidden
variable {V : Type}

def valid (F : Finset (V × V)) (f : V × V → V) : Prop :=
  ∀ e ∈ F, f e = e.1 ∨ f e = e.2

def inc (F : Finset (V × V)) (f : V × V → V) (x : V) : ℝ :=
  ∑ e ∈ F, flag (f e = x)

def down (l : V → ℕ) (F : Finset (V × V)) : Prop :=
  ∀ e ∈ F, l e.2 < l e.1

lemma canon_sides (l : V → ℕ) (x y : V) :
    (canon l x y = (x,y) ∨ canon l x y = (y,x)) := by
  unfold canon; split
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma canonical {l : V → ℕ} {F : Finset (V × V)} (hd : down l F) {e}
    (he : e ∈ F) : canon l e.1 e.2 = e ∧ canon l e.2 e.1 = e :=
  ⟨by simp [canon,hd e he], by simp [canon,not_lt.mpr (hd e he).le]⟩

lemma chain_one {l : V → ℕ} {F : Finset (V × V)} (hd : down l F)
    (hn : F.Nonempty) : ∃ f, chain l F 1 f := by
  obtain ⟨e,he⟩ := hn
  have hne : e.1 ≠ e.2 := fun h => (ne_of_lt (hd _ he)) (congrArg _ h.symm)
  let f := fun i : ℕ => if i = 0 then e.1 else e.2
  refine ⟨f,?_,?_⟩
  · intro i hi j hj hij
    unfold f at hij
    split at hij <;> split at hij <;> first | omega | exact False.elim (hne hij) | exact False.elim (hne hij.symm)
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simp only [f,if_pos rfl,if_neg Nat.one_ne_zero, zero_add,(canonical hd he).1]
    exact he

lemma put_edge {F : Finset (V × V)} {f : V × V → V} {e : V × V} {x : V}
    (he : e ∈ F) (hf : valid (F.erase e) f) (hx : x = e.1 ∨ x = e.2) :
    ∃ g, valid F g ∧ ∀ y, inc F g y = flag (x = y) + inc (F.erase e) f y := by
  let g := fun a => if a = e then x else f a
  refine ⟨g,?_,?_⟩
  · intro a ha
    by_cases hu : a=e
    · subst a; simpa [g] using hx
    · rw [show g a = f a from if_neg hu]
      exact hf a (mem_erase.mpr ⟨hu,ha⟩)
  · intro y
    unfold inc
    rw [←add_sum_erase _ _ he]
    have hge : g e = x := if_pos rfl
    rw [hge]
    exact congrArg _ (sum_congr rfl fun a h => by rw [show g a = f a from
      if_neg (mem_erase.mp h).1])

variable [Fintype V]
theorem forest_charge (l : V → ℕ) (F : Finset (V × V)) (hd : down l F) :
    ∃ f, valid F f ∧ ∀ x, inc F f x ≤ 1 + cycles l F := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  ·
    by_cases hn : F.Nonempty
    swap
    · refine ⟨Prod.fst, fun _ _ => Or.inl rfl,fun x => ?_⟩
      have h0 := not_nonempty_iff_eq_empty.mp hn
      rw [h0]
      simp only [inc,sum_empty]
      exact add_nonneg zero_le_one (cycles_nn _ _)
    have hrec (e : V × V) (he : e ∈ F) (x : V) (hx : x = e.1 ∨ x = e.2) :
        ∃ g, valid F g ∧
        ∃ f, valid (F.erase e) f ∧ (∀ z, inc (F.erase e) f z ≤ 1 + cycles l (F.erase e)) ∧
        ∀ z, inc F g z = flag (x=z) + inc (F.erase e) f z := by
      obtain ⟨f,hv,hc⟩ := ih _ (erase_ssubset he) (fun a ha => hd _ (mem_erase.mp ha).2)
      obtain ⟨g,hg,hg'⟩ := put_edge he hv hx
      exact ⟨g,hg,f,hv,hc,hg'⟩
    by_cases hall : ∀ x y, canon l x y ∈ F → ∃ z, z ≠ y ∧ canon l z x ∈ F ∧ canon l x z ∈ F
    · have hne : ∀ x, canon l x x ∉ F := by
        intro x he
        have ht := hd _ he
        simp [canon] at ht
      obtain ⟨k,hk,u,hu⟩ := cycle_exists l F hne (chain_one hd hn) hall
      let e := circuit l u 0
      have he := hu.2.2 0
      have hl : cycles l (F.erase e) + 1 ≤ cycles l F :=
        cycles_loss l (erase_subset e F) hk u hu (fun h => notMem_erase e F (h.2.2 0))
      obtain ⟨g,hg,f,_,hc,hg'⟩ := hrec _ he e.1 (Or.inl rfl)
      refine ⟨g,hg,fun x => ?_⟩
      rw [hg']
      linarith [hc x,flag_le (e.1 = x)]
    · push Not at hall
      obtain ⟨x,y,he,hl⟩ := hall
      let e := canon l x y
      have hx : x = e.1 ∨ x = e.2 := by
        rcases canon_sides l x y with h|h <;> simp [e,h]
      obtain ⟨g,hg,f,hv,hc,hg'⟩ := hrec e he x hx
      have hm := cycles_mono l (erase_subset e F)
      refine ⟨g,hg,fun z => ?_⟩
      rw [hg']
      by_cases hzx : x = z
      · subst z
        have hx0 : inc (F.erase e) f x = 0 := by
          apply sum_eq_zero
          intro a ha
          apply no
          intro hfx
          obtain ⟨hae,hF⟩ := mem_erase.mp ha
          obtain ⟨h₁,h₂⟩ := canonical hd hF
          have avoid (v : V) (hv₁ : canon l x v = a) (hv₂ : canon l v x = a) : False := by
            have hne : v ≠ y := fun heq => hae (by rw [heq] at hv₁; exact hv₁.symm)
            exact hl v hne (by rw [hv₂]; exact hF) (by rw [hv₁]; exact hF)
          rcases hv _ ha with h|h
          · exact avoid a.2 (by rw [←hfx,h]; exact h₁) (by rw [←hfx,h]; exact h₂)
          · exact avoid a.1 (by rw [←hfx,h]; exact h₂) (by rw [←hfx,h]; exact h₁)
        rw [hx0,yes rfl,add_zero]
        exact le_add_of_nonneg_right (cycles_nn _ _)
      · rw [no hzx,zero_add]
        exact (hc z).trans (add_le_add_right hm 1)
lemma simple_cost (l : V → ℕ) (F : Finset (V × V)) (hd : down l F) :
    ∃ f, valid F f ∧ ∀ x, inc F f x ≤ 4 + cycles l (heavy F) := by
  have hsub : heavy F ⊆ F := filter_subset _ _
  obtain ⟨f,hf,hg⟩ := forest_charge l (heavy F) (fun e he => hd _ (hsub he))
  let g := fun e => if e ∈ heavy F then f e else e.2
  refine ⟨g,?_,?_⟩
  · intro e _
    unfold g
    split
    · exact hf e (by assumption)
    · exact Or.inr rfl
  intro x
  let D := fun e : V × V => flag (e.2 = x ∧ e ∉ heavy F)
  have hD : ∑ e ∈ F, D e ≤ 3 := by
    by_cases hx : 4 ≤ (incomingEdges F x).card
    · have hz : ∑ e ∈ F, D e = 0 := by
        apply sum_eq_zero
        intro e he
        apply no
        rintro ⟨hee, hnot⟩
        exact hnot (mem_filter.mpr ⟨he,hee.symm ▸ hx⟩)
      rw [hz]
      norm_num
    · calc
        _ ≤ ∑ e ∈ F, flag (e.2 = x) := sum_le_sum fun _ _ => flag_mono And.left
        _ = ((incomingEdges F x).card : ℝ) := by simp [flag,incomingEdges,sum_boole]
        _ ≤ 3 := by exact_mod_cast show (incomingEdges F x).card ≤ 3 by omega
  have he : inc F g x = inc (heavy F) f x + ∑ e ∈ F, D e := by
    unfold inc
    have hfilter : F.filter (fun e => e ∈ heavy F) = heavy F := by
      ext e
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
    have hdif : ∑ e ∈ heavy F, flag (f e = x) =
        ∑ e ∈ F, if e ∈ heavy F then flag (f e = x) else 0 := by
      rw [←sum_filter,hfilter]
    rw [hdif,←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hm : e ∈ heavy F <;> simp [hm,g,D,flag]
  rw [he]
  linarith [hg x]
end Hidden

/-! ## 12. A factorial-moment bound for repeated arrivals -/

namespace Hidden
variable {V S A : Type} {T : ℕ}

def three {U : Type} (i j k : U) (a : Fin 3) :=
  if a.val = 0 then i else if a.val = 1 then j else k
def four {U : Type} (i j k l : U) (a : Fin 4) :=
  if a.val = 0 then i else if a.val = 1 then j else if a.val = 2 then k else l

lemma three_inj {U : Type} {i j k : U} (h : i ≠ j) (a : i ≠ k) (b : j ≠ k) :
    Function.Injective (three i j k) := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp [three,h,h.symm,a,a.symm,b,b.symm] at huv ⊢

lemma four_inj {U : Type} {i j k l : U} (h : i ≠ j) (a : i ≠ k)
    (b : j ≠ k) (c : i ≠ l) (d : j ≠ l) (e : k ≠ l) :
    Function.Injective (four i j k l) := by
  intro u v huv
  fin_cases u <;> fin_cases v <;>
    simp [four,h,h.symm,a,a.symm,b,b.symm,c,c.symm,d,d.symm,e,e.symm] at huv ⊢

namespace Layout
variable (d : Layout V S A)
def repeatAt (x : V) (z : Fin T → S) (t : Fin T) : Prop :=
  d.src (z t) = x ∧ ∃ j < t, z j = z t

def repeated (x : V) (z : Fin T → S) := ∑ i, flag (d.repeatAt x z i)
def pair (x : V) (z : Fin T → S) (i j : Fin T) : Prop :=
  i ≠ j ∧ d.repeatAt x z i ∧ d.repeatAt x z j
def pairs (x : V) (z : Fin T → S) := ∑ i, ∑ j, flag (d.pair x z i j)

lemma pairs_nn (x : V) (z : Fin T → S) : 0 ≤ d.pairs x z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _

lemma repeat_le (x : V) (z : Fin T → S) : d.repeated x z ≤ 1 + d.pairs x z := by
  by_cases h : ∃ i, d.repeatAt x z i
  · obtain ⟨i,hi⟩ := h
    calc
      _ ≤ ∑ j, (flag (i=j) + flag (d.pair x z i j)) := by
        apply sum_le_sum
        intro j _
        by_cases he : i=j
        · rw [yes he]
          exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
        · rw [no he,zero_add]
          exact flag_mono fun p => ⟨he,hi,p⟩
      _ = 1 + ∑ j, flag (d.pair x z i j) := by
        rw [sum_add_distrib,sum_eq_single i]
        · rw [yes rfl]
        · exact fun j _ hj => no hj.symm
        · simp
      _ ≤ _ := add_le_add_right (single_le_sum
        (f:=fun i => ∑ j, flag (d.pair x z i j))
        (fun _ _ => sum_nonneg fun _ _ => flag_nn _) (mem_univ i)) _
  · have hn : ∀ i, ¬d.repeatAt x z i := fun i hi => h ⟨i,hi⟩
    simp only [repeated,no (hn _),sum_const_zero]
    exact add_nonneg zero_le_one (d.pairs_nn _ _)

def active (x : V) (s : S) := d.src s = x
def triple (z : Fin T → S) (i j k : Fin T) (s : S) : Prop :=
  Function.Injective (three i j k) ∧ ∀ a, z (three i j k a) = s
def quad (z : Fin T → S) (i j k l : Fin T) (s r : S) : Prop :=
  Function.Injective (four i j k l) ∧ ∀ a, z (four i j k l a) = four s r s r a

lemma pair_cover (x : V) (z : Fin T → S) (i j : Fin T) (h : d.pair x z i j) :
    (∃ k s, d.active x s ∧ triple z i j k s) ∨
    (∃ k l s r, d.active x s ∧ d.active x r ∧ quad z i j k l s r) := by
  obtain ⟨hij, ⟨hxi,k,hki,hk⟩,⟨hxj,l,hlj,hl⟩⟩ := h
  by_cases he : z i = z j
  · left
    obtain ⟨q,qi,qj,hq⟩ : ∃ q, i ≠ q ∧ j ≠ q ∧ z q = z i := by
      rcases lt_or_gt_of_ne hij with hlt|hgt
      · exact ⟨k,(ne_of_lt hki).symm,ne_of_gt (hki.trans hlt),hk⟩
      · exact ⟨l,ne_of_gt (hlj.trans hgt),(ne_of_lt hlj).symm,hl.trans he.symm⟩
    refine ⟨q,z i,hxi,three_inj hij qi qj,?_⟩
    intro a
    unfold three
    split
    · rfl
    split
    · exact he.symm
    · exact hq
  · right
    have hjk : j ≠ k := fun e => he (hk.symm.trans (congrArg z e.symm))
    have hil : i ≠ l := fun e => he ((congrArg z e).trans hl)
    have hkl : k ≠ l := fun e => he (hk.symm.trans ((congrArg z e).trans hl))
    refine ⟨k,l,z i,z j,hxi,hxj,
      four_inj hij (ne_of_gt hki) hjk hil (ne_of_gt hlj) hkl,?_⟩
    intro a
    unfold four
    split
    · rfl
    split
    · rfl
    split
    · exact hk
    · exact hl

variable [Fintype S] [Nonempty S]
def fanOut (x : V) : Finset S := univ.filter (d.active x)
lemma triple_prob (i j k : Fin T) (s : S) :
    mean (fun z => flag (triple z i j k s)) ≤ (1/(Fintype.card S:ℝ))^3 := by
  by_cases h : Function.Injective (three i j k)
  · simpa only [triple,h,true_and,Fintype.card_fin] using
      (scheduled _ h (fun _ => s)).le
  · simp only [triple,h,false_and,no not_false,mean_const]; positivity

lemma quad_prob (i j k l : Fin T) (s r : S) :
    mean (fun z => flag (quad z i j k l s r)) ≤ (1/(Fintype.card S:ℝ))^4 := by
  by_cases h : Function.Injective (four i j k l)
  · simpa only [quad,h,true_and,Fintype.card_fin] using
      (scheduled _ h (four s r s r)).le
  · simp only [quad,h,false_and,no not_false,mean_const]; positivity

omit [Nonempty S] in
lemma pair_sum (x : V) (z : Fin T → S) (i j : Fin T) :
    flag (d.pair x z i j) ≤
    (∑ k, ∑ s ∈ d.fanOut x, flag (triple z i j k s)) +
    (∑ k, ∑ l, ∑ s ∈ d.fanOut x, ∑ r ∈ d.fanOut x, flag (quad z i j k l s r)) := by
  have a (k : Fin T) (s : S) : 0 ≤ flag (triple z i j k s) := flag_nn _
  have b (k l : Fin T) (s r : S) : 0 ≤ flag (quad z i j k l s r) := flag_nn _
  have na (k) : 0 ≤ ∑ s ∈ d.fanOut x, flag (triple z i j k s) :=
    sum_nonneg fun _ _ => a _ _
  have nb1 k l s : 0 ≤ ∑ r ∈ d.fanOut x, flag (quad z i j k l s r) :=
    sum_nonneg fun _ _ => b _ _ _ _
  have nb2 k l : 0 ≤ ∑ s ∈ d.fanOut x, ∑ r ∈ d.fanOut x, flag (quad z i j k l s r) :=
    sum_nonneg fun _ _ => nb1 _ _ _
  have nb3 k : 0 ≤ ∑ l, ∑ s ∈ d.fanOut x, ∑ r ∈ d.fanOut x, flag (quad z i j k l s r) :=
    sum_nonneg fun _ _ => nb2 _ _
  by_cases h : d.pair x z i j
  · rcases d.pair_cover x z i j h with ⟨k,s,hs,ht⟩ | ⟨k,l,s,r,hs,hr,hq⟩
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun _ _ => nb3 _))
      refine le_trans ?_ (single_le_sum (fun k _ => na k) (mem_univ k))
      refine le_trans ?_ (single_le_sum (fun s _ => a k s) (mem_filter.mpr ⟨mem_univ s,hs⟩))
      exact flag_mono fun _ => ht
    · refine le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => na _)) ?_
      refine le_trans ?_ (single_le_sum (fun k _ => nb3 k) (mem_univ k))
      refine le_trans ?_ (single_le_sum (fun l _ => nb2 k l) (mem_univ l))
      refine le_trans ?_ (single_le_sum (fun s _ => nb1 k l s) (mem_filter.mpr ⟨mem_univ s,hs⟩))
      refine le_trans ?_ (single_le_sum (fun r _ => b k l s r) (mem_filter.mpr ⟨mem_univ r,hr⟩))
      exact flag_mono fun _ => hq
  · rw [no h]
    exact add_nonneg (sum_nonneg fun _ _ => na _) (sum_nonneg fun _ _ => nb3 _)

lemma pair_mean (x : V) (T : ℕ) :
    mean (fun z : Fin T → S => d.pairs x z) ≤
      (T:ℝ)^3 * (d.fanOut x).card * (1/(Fintype.card S:ℝ))^3 +
      (T:ℝ)^4 * (d.fanOut x).card^2 * (1/(Fintype.card S:ℝ))^4 := by
  simp only [pairs,mean_sum]
  calc
    _ ≤ ∑ _i : Fin T, ∑ _j : Fin T,
      ((∑ _k : Fin T, ∑ _s ∈ d.fanOut x, (1/(Fintype.card S:ℝ))^3) +
      (∑ _k : Fin T, ∑ _l : Fin T, ∑ _s ∈ d.fanOut x, ∑ _r ∈ d.fanOut x,
        (1/(Fintype.card S:ℝ))^4)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      refine (mean_le (fun z => d.pair_sum x z i j)).trans ?_
      simp only [mean_add,mean_sum]
      exact add_le_add (sum_le_sum fun k _ => sum_le_sum fun s _ => triple_prob i j k s)
        (sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun s _ =>
          sum_le_sum fun r _ => quad_prob i j k l s r)
    _ = _ := by simp [nsmul_eq_mul]; ring
end Layout
end Hidden

/-! ## 13. A legal offline assignment of all arrivals -/

namespace Hidden
variable {V S A : Type} {T : ℕ}

def seen (z : Fin T → S) (t : Fin T) := ∃ j < t, z j = z t

def traffic (f : Fin T → V) (x : V) := ∑ t, flag (f t = x)
def maximum [Fintype V] [Nonempty V] (f : Fin T → V) :=
  (univ : Finset V).sup' univ_nonempty (traffic f)

namespace Layout
variable (d : Layout V S A)

def assign (f : V × V → V) (w : World V S A T) (t : Fin T) : V :=
  w.1 (if seen w.2.2 t then d.src (w.2.2 t) else f (d.arc w.2.1 (w.2.2 t)))

lemma assign_ok (f : V × V → V) (w : World V S A T)
    (hf : valid (d.sample w.2.2 w.2.1) f) (t : Fin T) :
    d.assign f w t ∈ d.edge w t := by
  simp only [assign,edge,mem_insert,mem_singleton]
  split
  · exact Or.inl rfl
  · have h := hf (d.arc w.2.1 (w.2.2 t)) (mem_image.mpr ⟨t,mem_univ _,rfl⟩)
    exact h.imp (congrArg w.1) (congrArg w.1)

variable [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] in
lemma traffic_bound {slot : V × V → S} (hs : d.SlotMap slot)
    (f : V × V → V) (w : World V S A T) (x : V) :
    traffic (d.assign f w) (w.1 x) ≤
    d.repeated x w.2.2 + inc (d.sample w.2.2 w.2.1) f x := by
  let u := w.2.1
  let z := w.2.2
  let J := univ.filter fun t => ¬seen z t
  let e := fun t => d.arc u (z t)
  have hj : Set.InjOn e J := by
    intro i hi j hj he
    have hzi := (mem_filter.mp hi).2
    have hzj := (mem_filter.mp hj).2
    have heq := d.simple hs u he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hzj ⟨i,h,heq⟩)
    · exact h
    · exact False.elim (hzi ⟨j,h,heq.symm⟩)
  have hsub : J.image e ⊆ d.sample z u := image_subset_image (filter_subset _ _)
  calc
    _ = d.repeated x z + ∑ t ∈ J, flag (f (e t) = x) := by
      unfold traffic repeated J
      rw [sum_filter,←sum_add_distrib]
      apply sum_congr rfl
      intro t _
      change flag (w.1 (if seen z t then d.src (z t) else f (e t)) = w.1 x) =
        flag (d.src (z t) = x ∧ seen z t) + if ¬seen z t then flag (f (e t) = x) else 0
      by_cases ht : seen z t <;> simp [ht,flag]
    _ = d.repeated x z + inc (J.image e) f x := by
      rw [inc,sum_image hj]
    _ ≤ _ := add_le_add_right (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => flag_nn _)) _

variable [Fintype V] [Nonempty V]
def choices (w : World V S A T) := univ.filter fun f : Fin T → V => ∀ t, f t ∈ d.edge w t

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [Nonempty V] in
lemma choices_ne (w : World V S A T) : (d.choices w).Nonempty := by
  refine ⟨fun t => w.1 (d.src (w.2.2 t)),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact fun t => mem_insert_self _ _

def offline (w : World V S A T) := (d.choices w).inf' (d.choices_ne w) maximum

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] in
theorem offline_bound {slot : V × V → S} (hs : d.SlotMap slot)
    (w : World V S A T) :
    d.offline w ≤ (5 + cycles d.lv (heavy (d.sample w.2.2 w.2.1))) +
      ∑ x, d.pairs x w.2.2 := by
  obtain ⟨f,hf,hg⟩ := simple_cost d.lv (d.sample w.2.2 w.2.1) (fun _ h => d.downward h)
  have hmem : d.assign f w ∈ d.choices w :=
    mem_filter.mpr ⟨mem_univ _, d.assign_ok f w hf⟩
  refine (inf'_le maximum hmem).trans ?_
  apply sup'_le
  intro y _
  obtain ⟨x,rfl⟩ := w.1.surjective y
  have hr := d.repeat_le x w.2.2
  have hx := single_le_sum (f:=fun x => d.pairs x w.2.2)
    (fun x _ => d.pairs_nn x _) (mem_univ x)
  linarith [d.traffic_bound hs f w x,hg x]

def repeatBudget (T : ℕ) (x : V) : ℝ :=
  (T:ℝ)^3 * (d.fanOut x).card * (1/(Fintype.card S:ℝ))^3 +
  (T:ℝ)^4 * (d.fanOut x).card^2 * (1/(Fintype.card S:ℝ))^4

theorem offline_mean {slot : V × V → S} (hs : d.SlotMap slot)
    (T : ℕ) (hk : sqnorm (d.kernel slot T) ≤ (1/2:ℝ)^2)
    (hb : ∑ x, d.repeatBudget T x ≤ 1) :
    mean (fun w : World V S A T => d.offline w) ≤ 7 := by
  refine (mean_le (fun w : World V S A T => d.offline_bound hs w)).trans ?_
  rw [mean_add,mean_add,mean_const]
  have he : mean (fun w : World V S A T =>
      cycles d.lv (heavy (d.sample w.2.2 w.2.1))) ≤ 1 := by
    rw [mean_pair]
    simp only [mean_const]
    exact d.expected_cycles slot hs T hk
  have hr : mean (fun w : World V S A T => ∑ x, d.pairs x w.2.2) ≤ 1 := by
    rw [mean_sum]
    refine le_trans ?_ hb
    refine sum_le_sum fun x _ => ?_
    simp only [mean_pair,mean_const]
    exact d.pair_mean x T
  linarith
end Layout
end Hidden

/-! ## 14. Averaging a mixed policy and extracting one fixed graph -/

namespace Hidden
variable {V S A R : Type} {T : ℕ}

lemma compare_means {Ω : Type} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ)
    (h : mean f ≤ mean g) : ∃ w, f w ≤ g w := by
  unfold mean at h
  have he := (div_le_div_iff_of_pos_right (by positivity : 0 < (Fintype.card Ω:ℝ))).mp h
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty he
  exact ⟨w,hw⟩

namespace Layout
variable [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
  [Fintype A] [Nonempty A] [Fintype R] (d : Layout V S A)

def running (q : R → ℝ) (a : R → World V S A T → Fin T → V) (w : World V S A T) :=
  ∑ r, q r * maximum (a r w)

structure Budget (D T : ℕ) where
  slot : V × V → S
  simple : d.SlotMap slot
  transposition : ∀ y, d.Flip y
  horizon : 0 < T
  major : ∀ i ∈ range D, 2 ≤ (T:ℝ) * mass (d.highHit i)
  exact : ∀ i ∈ range D, mass (d.highHit i) ≤ 2 * mass (d.exactHit i)
  cap : ℕ → ℝ
  incoming : ∀ i ∈ range D, ∀ y, d.lv y = i → d.incoming y ≤ cap i
  small : ∀ i ∈ range D, mass (d.exactHit i) * cap i ≤ 1/(16*(T:ℝ)^2)
  trace : sqnorm (d.kernel slot T) ≤ (1/2:ℝ)^2
  repeats : ∑ x, d.repeatBudget T x ≤ 1

theorem fixed_graph {D : ℕ} (b : d.Budget D T)
    (q : R → ℝ) (hn : ∀ r, 0 ≤ q r) (hp : ∑ r, q r = 1)
    (a : R → World V S A T → Fin T → V) (ha : ∀ r, d.Online (a r)) :
    ∃ g : Equiv.Perm V × (S → A),
      (D:ℝ) / 56 * mean (fun z : Fin T → S => d.offline (g.1,g.2,z)) ≤
        mean (fun z : Fin T → S => running q a (g.1,g.2,z)) := by
  have hlo : (D:ℝ) / 8 ≤ mean (running q a) := by
    unfold running
    rw [mean_sum]
    calc
      _ = ∑ r, q r * ((D:ℝ)/8) := by rw [←sum_mul,hp,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun r _ => ?_
        rw [mean_smul]
        refine mul_le_mul_of_nonneg_left ?_ (hn r)
        refine (d.root_bound b.transposition (ha r) D b.horizon b.major b.exact
          b.cap b.incoming b.small).trans ?_
        exact mean_le fun w => le_sup' (traffic (a r w)) (mem_univ _)
  have hup := d.offline_mean b.simple T b.trace b.repeats
  have hb : (D:ℝ) / 56 * mean (fun w : World V S A T => d.offline w) ≤ mean (running q a) := by
    calc
      _ ≤ (D:ℝ)/56 * 7 := mul_le_mul_of_nonneg_left hup (by positivity)
      _ = (D:ℝ)/8 := by ring
      _ ≤ _ := hlo
  apply compare_means
  rw [mean_smul]
  simp only [mean_pair] at hb ⊢
  exact hb
end Layout
end Hidden

/-! ## 15. Tier sizes and their arithmetic -/

namespace Hidden.Family

def P : ℕ → ℕ
  | 0 => 1
  | j+1 => P j * (1 + 16 * (2^(j+1))^2)

def L (D : ℕ) := (P D)^2
def b (D i : ℕ) := 2^(D-i)
def q (D i : ℕ) := L D * b D i
def m (D i : ℕ) := if i < D then 16 * b D i * P (D - (i+1)) else 1
def N (D i : ℕ) := q D i * m D i
def H (D i : ℕ) := L D * P (D - (i+1))
def horizon (D : ℕ) := ∑ i ∈ range D, H D i * b D i

lemma P_pos (D : ℕ) : 0 < P D := by
  induction D with
  | zero => simp [P]
  | succ d ih => rw [P]; positivity

lemma L_pos (D : ℕ) : 0 < L D := pow_pos (P_pos _) _
lemma b_pos (D i : ℕ) : 0 < b D i := by unfold b; positivity
lemma q_pos (D i : ℕ) : 0 < q D i := Nat.mul_pos (L_pos _) (b_pos _ _)
lemma m_pos (D i : ℕ) : 0 < m D i := by
  unfold m; split
  · exact Nat.mul_pos (Nat.mul_pos (by decide) (b_pos _ _)) (P_pos _)
  · exact Nat.zero_lt_one
lemma H_pos (D i : ℕ) : 0 < H D i := Nat.mul_pos (L_pos _) (P_pos _)
lemma T_pos {D : ℕ} (h : 0 < D) : 0 < horizon D :=
  lt_of_lt_of_le (Nat.mul_pos (H_pos D 0) (b_pos D 0))
    (single_le_sum (f:=fun i => H D i * b D i) (fun _ _ => Nat.zero_le _) (mem_range.mpr h))

lemma b_lower {D i : ℕ} (h : i < D) : 2 ≤ b D i :=
  (Nat.pow_one 2) ▸ Nat.pow_le_pow_right (n:=2) (by omega) (show 1 ≤ D-i by omega)

lemma P_lower {D : ℕ} (h : 0 < D) : 16 * b D 0 ^ 2 ≤ P D := by
  cases D with
  | zero => omega
  | succ d =>
    rw [P]
    unfold b
    have hp := P_pos d
    simpa using (show 16 * (2^(d+1))^2 ≤ P d * (1 + 16 * (2^(d+1))^2) from
      (Nat.le_add_left _ 1).trans (Nat.le_mul_of_pos_left _ hp))

lemma P_upper (D : ℕ) : P D ≤ 2^(D*D+6*D) := by
  induction D with
  | zero => simp [P]
  | succ d ih =>
    rw [P]
    have x : 0 < (2^(d+1):ℕ)^2 := by positivity
    have y : 1+16*(2^(d+1):ℕ)^2 ≤ 2^5*(2^(d+1))^2 := by norm_num; omega
    calc
      _ ≤ 2^(d*d+6*d) * (2^5*(2^(d+1))^2) := Nat.mul_le_mul ih y
      _ = _ := by
        rw [←pow_mul,←pow_add,←pow_add]
        congr 1
        ring

lemma n_upper {D : ℕ} (h : 0 < D) : L D * P D ≤ 2^(21*D^2) := by
  calc
    _ = (P D)^3 := by unfold L; ring
    _ ≤ (2^(D*D+6*D))^3 := Nat.pow_le_pow_left (P_upper D) _
    _ = 2^((D*D+6*D)*3) := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

lemma N_eq {D i : ℕ} (h : i < D) :
    N D i = 16 * (b D i)^2 * H D i := by
  simp only [N,q,m,H,if_pos h]
  ring

lemma tel (D : ℕ) (f g : ℕ → ℕ) (h : ∀ i < D, g i = f i + g (i+1))
    (i : ℕ) (hi : i ≤ D) :
    (∑ j ∈ range D, if i ≤ j then f j else 0) + g D = g i := by
  induction D with
  | zero =>
    have : i=0 := by omega
    simp [this]
  | succ d ih =>
    rcases eq_or_lt_of_le hi with rfl|hlt
    · rw [sum_eq_zero,zero_add]
      exact fun j hj => if_neg (not_le.mpr (mem_range.mp hj))
    · have hg := ih (fun j hj => h j (by omega)) (by omega)
      rw [sum_range_succ,if_pos (show i ≤ d by omega),add_assoc,← h d (by omega)]
      exact hg

lemma tail_N (D i : ℕ) (hi : i ≤ D) :
    (∑ j ∈ range (D+1), if i ≤ j then N D j else 0) = L D * P (D-i) := by
  have h : ∀ j < D, L D * P (D-j) = N D j + L D * P (D-(j+1)) := by
    intro j hj
    rw [N_eq hj]
    unfold H b
    have e : D-j = D-(j+1)+1 := by omega
    rw [e,P]
    ring
  rw [sum_range_succ,if_pos hi]
  have he : N D D = L D * P (D-D) := by simp [N,q,m,b,P]
  rw [he]
  exact tel D (N D) (fun j => L D * P (D-j)) h i hi

lemma tail_b (D i : ℕ) (hi : i ≤ D) :
    (∑ j ∈ range D, if i ≤ j then b D j else 0) + 2 = 2 * b D i := by
  have h : ∀ j < D, 2 * b D j = b D j + 2 * b D (j+1) := by
    intro j hj
    unfold b
    rw [show D-j = D-(j+1)+1 by omega, pow_succ]
    ring
  simpa only [show 2*b D D = 2 by simp [b]] using
    tel D (b D) (fun j => 2 * b D j) h i hi

lemma b_sum (D : ℕ) : ∑ i ∈ range D, b D i ≤ 2 * b D 0 := by
  have h := tail_b D 0 (Nat.zero_le _)
  simp only [Nat.zero_le,if_true] at h
  omega

lemma inv_sq (D : ℕ) :
    ∑ i ∈ range D, 1 / (b D i:ℝ)^2 ≤ 1 := by
  induction D with
  | zero => simp
  | succ D ih =>
    have he (i : ℕ) (hi : i ∈ range D) :
        1 / (b (D+1) i:ℝ)^2 = (1/4:ℝ) * (1 / (b D i:ℝ)^2) := by
      have hh := mem_range.mp hi
      unfold b
      rw [show D+1-i = D-i+1 by omega,pow_succ]
      push_cast
      have h : 0 < (2:ℝ)^(D-i) := by positivity
      field_simp
      ring
    rw [sum_range_succ,sum_congr rfl he,←mul_sum,show b (D+1) D=2 by simp [b]]
    push_cast
    linarith
end Hidden.Family

/-! ## 16. Concrete vertex, slot and selector types -/

namespace Hidden.Family

abbrev Vtx (D : ℕ) := Σ i : Fin (D+1), Fin (q D i.val) × Fin (m D i.val)
abbrev Up (D i : ℕ) := {v : Vtx D // i < v.1.val}
abbrev Slot (D : ℕ) := Σ i : Fin D, Up D i.val × Fin (q D i.val)
abbrev Pick (D : ℕ) := ∀ i : Fin (D+1), Fin (m D i.val)

def apex (D : ℕ) : Vtx D :=
  ⟨Fin.last D,⟨0,q_pos _ _⟩,⟨0,m_pos _ _⟩⟩

instance nonemptyV (D : ℕ) : Nonempty (Vtx D) := ⟨apex D⟩
instance nonemptyA (D : ℕ) : Nonempty (Pick D) := ⟨fun _ => ⟨0,m_pos _ _⟩⟩
instance nonemptyS (D : ℕ) [NeZero D] : Nonempty (Slot D) :=
  ⟨⟨⟨0,NeZero.pos D⟩, ⟨apex D, NeZero.pos D⟩, ⟨0,q_pos _ _⟩⟩⟩

def fam (D : ℕ) : Layout (Vtx D) (Slot D) (Pick D) where
  root := apex D
  lv v := v.1.val
  src s := s.2.1.val
  dst s a := ⟨s.1.castSucc,s.2.2,a s.1.castSucc⟩
  low s := s.1.val
  high s := s.2.1.property
  level _ _ := rfl
  top y := Nat.le_of_lt_succ y.1.isLt

variable {D : ℕ}

def swapUp (i : Fin D) (y : Vtx D) : Equiv.Perm (Up D i.val) :=
  if h : i.val < y.1.val then
    Equiv.swap (⟨apex D,i.isLt⟩ : Up D i.val) ⟨y,h⟩
  else Equiv.refl _

lemma swapUp_inv (i : Fin D) (y : Vtx D) (x : Up D i.val) :
    swapUp i y (swapUp i y x) = x := by
  unfold swapUp
  split <;> simp

lemma swapUp_eq (i : Fin D) (y : Vtx D) (x : Up D i.val) (h : i.val < y.1.val) :
    (swapUp i y x).val = Equiv.swap (apex D) y x.val := by
  rw [swapUp,dif_pos h]
  by_cases e : x.val = apex D
  · have he : x = ⟨apex D,i.isLt⟩ := Subtype.ext e
    rw [he,Equiv.swap_apply_left]
    exact (Equiv.swap_apply_left _ _).symm
  by_cases f : x.val = y
  · have hf : x = ⟨y,h⟩ := Subtype.ext f
    rw [hf,Equiv.swap_apply_right]
    exact (Equiv.swap_apply_right _ _).symm
  · have h₁ : x ≠ ⟨apex D,i.isLt⟩ := fun he => e (congrArg Subtype.val he)
    have h₂ : x ≠ ⟨y,h⟩ := fun he => f (congrArg Subtype.val he)
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,Equiv.swap_apply_of_ne_of_ne e f]

def exchange (y : Vtx D) : (fam D).Flip y where
  p s := ⟨s.1,swapUp s.1 y s.2.1,s.2.2⟩
  inv := by
    rintro ⟨i,x,b⟩
    simp only [swapUp_inv]
  fixed := by
    rintro ⟨i,x,b⟩ hi
    change y.1.val ≤ i.val at hi
    simp only [swapUp,dif_neg (not_lt.mpr hi),Equiv.refl_apply]
  low _ := rfl
  src s h := by
    have hd : (fun a b : Vtx D => Classical.propDecidable (a=b)) =
        (inferInstance : DecidableEq (Vtx D)) := Subsingleton.elim _ _
    rw [hd]
    exact swapUp_eq s.1 y s.2.1 h
  dst _ _ := rfl

variable [NeZero D]
def locate (e : Vtx D × Vtx D) : Slot D :=
  if h : e.2.1.val < e.1.1.val then
    ⟨⟨e.2.1.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ e.1.1.isLt)⟩,
      ⟨e.1,h⟩,e.2.2.1⟩
  else Classical.choice inferInstance

theorem locates (D : ℕ) [NeZero D] : (fam D).SlotMap locate := by
  rintro ⟨i,⟨x,hx⟩,j⟩ a
  unfold locate
  exact dif_pos hx

omit [NeZero D] in
lemma pick_prob (i : Fin (D+1)) (u : Fin (m D i.val)) :
    mean (fun a : Pick D => flag (a i = u)) = 1/(m D i.val:ℝ) := by
  let _ : ∀ j : Fin (D+1), Nonempty (Fin (m D j.val)) := fun j => ⟨⟨0,m_pos _ _⟩⟩
  let e := Equiv.piSplitAt i (fun j => Fin (m D j.val))
  have h := mean_equiv e (fun p => flag (p.1 = u))
  rw [mean_pair (fun p : Fin (m D i.val) ×
      ((j : {j : Fin (D+1) // j ≠ i}) → Fin (m D j.val.val)) => flag (p.1 = u))] at h
  simp only [mean_const,mean_eq,Fintype.card_fin] at h
  exact h

lemma chance_eq (x y : Vtx D) :
    (fam D).chance locate (x,y) =
      if y.1.val < x.1.val then 1/(m D y.1.val:ℝ) else 0 := by
  by_cases h : y.1.val < x.1.val
  · rw [if_pos h,←pick_prob y.1 y.2.2]
    apply mean_congr
    intro a
    obtain ⟨⟨i,hi⟩,j,u⟩ := y
    change i < x.1.val at h
    unfold locate
    simp only [dif_pos h]
    change flag ((x,(⟨⟨i,hi⟩,j,a ⟨i,hi⟩⟩ : Vtx D)) = (x,⟨⟨i,hi⟩,j,u⟩)) =
      flag (a ⟨i,hi⟩ = u)
    simp
  · rw [if_neg h]
    unfold Layout.chance
    have hn (a : Pick D) :
        ((fam D).src (locate (x,y)),(fam D).dst (locate (x,y)) a) ≠ (x,y) := by
      intro he
      have hd : ∀ e : Vtx D × Vtx D, e.2.1.val < e.1.1.val →
          e ≠ (x,y) := by
        rintro _ hh rfl
        exact h hh
      exact hd _ ((fam D).high _) he
    simp only [no (hn _),mean_const]
end Hidden.Family

/-! ## 17. Population sizes and root-slot counts -/

namespace Hidden.Family
variable {D : ℕ}

lemma vertex_sum {R : Type} [AddCommMonoid R] (D : ℕ) (f : ℕ → R) :
    (∑ v : Vtx D, f v.1.val) = ∑ i ∈ range (D+1), N D i • f i := by
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range (fun i => N D i • f i)]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,N]

lemma card_V (D : ℕ) : Fintype.card (Vtx D) = L D * P D := by
  have h := tail_N D 0 (Nat.zero_le _)
  simp only [Nat.zero_le,if_true,Nat.sub_zero] at h
  have he := vertex_sum D (fun _ => (1:ℕ))
  simpa using he.trans (by simpa using h : (∑ i ∈ range (D+1), N D i • (1:ℕ)) = L D * P D)

lemma card_up (D i : ℕ) (hi : i < D) : Fintype.card (Up D i) = H D i := by
  rw [Fintype.card_subtype]
  have he := sum_boole (R:=ℕ) (fun v : Vtx D => i < v.1.val) univ
  simp only [Nat.cast_id] at he
  rw [←he]
  rw [vertex_sum D (fun j => if i < j then (1:ℕ) else 0)]
  have h := tail_N D (i+1) hi
  simp only [smul_eq_mul,mul_ite,mul_zero,mul_one,←Nat.succ_le_iff]
  exact h

lemma top_none (D : ℕ) : Fintype.card (Up D D) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨x,h⟩ => (not_lt.mpr (Nat.le_of_lt_succ x.1.isLt)) h⟩

lemma card_S (D : ℕ) : Fintype.card (Slot D) = L D * horizon D := by
  rw [Fintype.card_sigma,horizon,mul_sum,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_prod,Fintype.card_fin,card_up D i.val i.isLt,q]
  ring

lemma parent_count (D : ℕ) (x : Vtx D) (f : ℕ → ℝ) :
    (∑ s : Slot D, flag ((fam D).src s = x) * f ((fam D).low s)) =
    ∑ i ∈ range D, if i < x.1.val then (q D i:ℝ) * f i else 0 := by
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  change (∑ v : Up D i.val, ∑ _ : Fin (q D i.val), flag (v.val = x) * f i.val) = _
  by_cases h : i.val < x.1.val
  · rw [if_pos h,sum_eq_single (⟨x,h⟩ : Up D i.val)]
    · simp
    · intro v _ hv
      have hne : v.val ≠ x := fun he => hv (Subtype.ext he)
      simp [hne]
    · simp
  · rw [if_neg h]
    apply sum_eq_zero
    intro v _
    have hne : v.val ≠ x := fun he => h (he ▸ v.property)
    simp [hne]

lemma fan_size (x : Vtx D) :
    ((fam D).fanOut x).card ≤ L D * (2 * b D 0) := by
  have h := parent_count D x (fun _ => 1)
  have he : (((fam D).fanOut x).card : ℝ) =
      ∑ i ∈ range D, if i < x.1.val then (q D i:ℝ) else 0 := by
    simp only [mul_one] at h
    rw [←h,Layout.fanOut,←sum_boole]
    apply sum_congr rfl
    intro s _
    unfold Layout.active
    by_cases he : (fam D).src s = x <;> simp [he]
  have hh : ∑ i ∈ range D, q D i ≤ L D * (2 * b D 0) := by
    unfold q
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ (b_sum D)
  have bound : (((fam D).fanOut x).card:ℝ) ≤ ((L D * (2 * b D 0) : ℕ):ℝ) := by
    rw [he]
    apply le_trans _ (Nat.cast_le.mpr hh)
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro i _
    split <;> simp
  exact_mod_cast bound

lemma apex_count (D : ℕ) (P : ℕ → Prop) :
    (∑ s : Slot D, flag ((fam D).src s = (fam D).root ∧ P ((fam D).low s))) =
    ∑ i ∈ range D, (q D i:ℝ) * flag (P i) := by
  simp only [flag_and]
  rw [parent_count D (fam D).root (fun i => flag (P i))]
  apply sum_congr rfl
  intro i hi
  exact if_pos (mem_range.mp hi)

lemma exact_size (D i : ℕ) (hi : i < D) :
    (∑ s : Slot D, flag ((fam D).exactHit i s)) = (q D i:ℝ) := by
  unfold Layout.exactHit
  rw [apex_count D (fun j => i = j),sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp
  · intro j _ hj
    rw [no hj.symm,mul_zero]

lemma high_size (D i : ℕ) :
    (∑ s : Slot D, flag ((fam D).highHit i s)) =
    (L D:ℝ) * ↑(∑ j ∈ range D, if i ≤ j then b D j else 0) := by
  unfold Layout.highHit
  rw [apex_count D (fun j => i ≤ j),Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hij : i ≤ j <;> simp [hij,q]
end Hidden.Family

/-! ## 18. Marginal probabilities and interference control -/

namespace Hidden
namespace Layout
variable {V S A : Type} [Fintype V] [Fintype S] [Fintype A]
  [Nonempty S] [Nonempty A] (d : Layout V S A)

omit [Nonempty S] in
lemma incidence {slot : V × V → S} (hs : d.SlotMap slot) (T : ℕ) (y : V) :
    (T:ℝ) * d.incoming y ≤ ∑ x, d.weight slot T (x,y) := by
  let g := fun (s : S) (a : A) (x : V) => flag ((d.src s,d.dst s a) = (x,y))
  have hi (s : S) (a : A) :
      flag (d.src s ≠ d.root ∧ d.dst s a = y) ≤ ∑ x, g s a x := by
    refine le_trans ?_ (single_le_sum (f:=g s a) (fun _ _ => flag_nn _) (mem_univ (d.src s)))
    exact flag_mono fun h => Prod.ext rfl h.2
  have hu (x : V) : (∑ s, mean (fun a => g s a x)) = d.chance slot (x,y) := by
    rw [sum_eq_single_of_mem (slot (x,y)) (mem_univ _)]
    · rfl
    · intro s _ hne
      have hz (a : A) : g s a x = 0 := no fun he =>
        hne ((hs s a).symm.trans (congrArg slot he))
      simp only [hz,mean_const]
  unfold incoming
  refine (mul_le_mul_of_nonneg_left
    (mean_le (fun s => mean_le (hi s))) (Nat.cast_nonneg T)).trans ?_
  simp only [mean_sum]
  have hh (x : V) :
      (T:ℝ) * mean (fun s => mean (fun a => g s a x)) = d.weight slot T (x,y) := by
    unfold weight
    rw [show mean (fun s => mean (fun a => g s a x)) = d.chance slot (x,y) / Fintype.card S
      from congrArg (fun z : ℝ => z/Fintype.card S) (hu x)]
    ring
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun x _ => hh x)
end Layout

namespace Family
variable {D : ℕ} [NeZero D]
omit [NeZero D] in
lemma exact_mass {i : ℕ} (hi : i < D) :
    mass ((fam D).exactHit i) = (b D i:ℝ)/horizon D := by
  have h : 0 < (L D:ℝ) := by exact_mod_cast L_pos D
  unfold mass mean
  rw [exact_size _ _ hi,card_S,q]
  push_cast
  rw [mul_div_mul_left _ _ h.ne']

omit [NeZero D] in
lemma high_mass {i : ℕ} (hi : i < D) :
    mass ((fam D).highHit i) = (↑(2*b D i - 2 : ℕ) : ℝ)/horizon D := by
  have h : 0 < (L D:ℝ) := by exact_mod_cast L_pos D
  have hsum := tail_b D i hi.le
  unfold mass mean
  rw [high_size D i,card_S,←hsum,Nat.add_sub_cancel,Nat.cast_mul,mul_div_mul_left _ _ h.ne']

lemma many_hits (i : ℕ) (hi : i ∈ range D) :
    2 ≤ (horizon D:ℝ) * mass ((fam D).highHit i) := by
  have ht : 0 < (horizon D:ℝ) := by exact_mod_cast T_pos (NeZero.pos D)
  rw [high_mass (mem_range.mp hi),mul_div_cancel₀ _ ht.ne']
  have hb := b_lower (mem_range.mp hi)
  exact_mod_cast (show 2 ≤ 2*b D i - 2 by omega)

omit [NeZero D] in
lemma selected_hits (i : ℕ) (hi : i ∈ range D) :
    mass ((fam D).highHit i) ≤ 2 * mass ((fam D).exactHit i) := by
  rw [high_mass (mem_range.mp hi),exact_mass (mem_range.mp hi),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)

lemma weight_eq (x y : Vtx D) :
    (fam D).weight locate (horizon D) (x,y) =
      if y.1.val < x.1.val then 1/((L D:ℝ) * m D y.1.val) else 0 := by
  have hl : 0 < (L D:ℝ) := by exact_mod_cast L_pos D
  have ht : 0 < (horizon D:ℝ) := by exact_mod_cast T_pos (NeZero.pos D)
  have hm : 0 < (m D y.1.val:ℝ) := by exact_mod_cast m_pos _ _
  rw [Layout.weight, chance_eq,card_S,Nat.cast_mul]
  split
  · field_simp
  · rw [mul_zero]

lemma col_weight (y : Vtx D) :
    (∑ x, (fam D).weight locate (horizon D) (x,y)) =
      (Fintype.card (Up D y.1.val):ℝ) / ((L D:ℝ) * m D y.1.val) := by
  simp only [weight_eq]
  rw [←sum_filter,sum_const, nsmul_eq_mul,Fintype.card_subtype]
  ring

lemma col_exact (y : Vtx D) (hi : y.1.val < D) :
    (∑ x, (fam D).weight locate (horizon D) (x,y)) =
      1/(16 * (b D y.1.val:ℝ)) := by
  rw [col_weight,card_up _ _ hi,H,m,if_pos hi]
  have hl : 0 < (L D:ℝ) := by exact_mod_cast L_pos D
  have hp : 0 < (P (D-(y.1.val+1)):ℝ) := by exact_mod_cast P_pos _
  have hb : 0 < (b D y.1.val:ℝ) := by exact_mod_cast b_pos _ _
  push_cast
  field_simp

def cap (D i : ℕ) : ℝ := (1/(16*(b D i:ℝ))) / horizon D

lemma cap_ok (i : ℕ) (hi : i ∈ range D) (y : Vtx D) (hy : (fam D).lv y = i) :
    (fam D).incoming y ≤ cap D i := by
  have ht : 0 < (horizon D:ℝ) := by exact_mod_cast T_pos (NeZero.pos D)
  change y.1.val = i at hy
  subst i
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm,← col_exact y (mem_range.mp hi)]
  exact (fam D).incidence (locates D) _ y

lemma cap_product (i : ℕ) (hi : i ∈ range D) :
    mass ((fam D).exactHit i) * cap D i ≤ 1/(16*(horizon D:ℝ)^2) := by
  have hb : 0 < (b D i:ℝ) := by exact_mod_cast b_pos _ _
  have ht : 0 < (horizon D:ℝ) := by exact_mod_cast T_pos (NeZero.pos D)
  rw [exact_mass (mem_range.mp hi),cap]
  exact le_of_eq (by field_simp)
end Family
end Hidden

/-! ## 19. Frobenius and repeat budgets for the constructed family -/

namespace Hidden.Family
variable {D : ℕ} [NeZero D]

def density (D i : ℕ) : ℝ := 1/(16 * (N D i:ℝ))

lemma charge_eq (x y : Vtx D) :
    (fam D).charge locate (horizon D) (x,y) =
      if y.1.val < x.1.val then density D y.1.val else 0 := by
  rw [Layout.charge, weight_eq]
  split
  next h =>
    have hy : y.1.val < D := h.trans_le (Nat.le_of_lt_succ x.1.isLt)
    rw [col_exact y hy,density,N,q]
    push_cast
    have hl : 0 < (L D:ℝ) := by exact_mod_cast L_pos D
    have hb : 0 < (b D y.1.val:ℝ) := by exact_mod_cast b_pos _ _
    have hm : 0 < (m D y.1.val:ℝ) := by exact_mod_cast m_pos _ _
    field_simp
  next => rw [zero_mul]

def triangle (x y : Vtx D) : ℝ :=
  if y.1.val < x.1.val then (density D y.1.val)^2 else 0

lemma split_square (x y : Vtx D) :
    ((fam D).kernel locate (horizon D) x y)^2 = triangle x y + triangle y x := by
  rw [Layout.kernel,canon]
  have hv (z : Vtx D) : (fam D).lv z = z.1.val := rfl
  rw [hv,hv]
  by_cases h : y.1.val < x.1.val
  · rw [if_pos h,charge_eq,if_pos h,triangle,triangle,if_pos h,if_neg (not_lt_of_ge h.le)]
    simp
  · rw [if_neg h,charge_eq,triangle,triangle,if_neg h]
    split <;> simp

omit [NeZero D] in
lemma col_sq (y : Vtx D) :
    (∑ x, triangle x y) =
      (Fintype.card (Up D y.1.val) : ℝ) * (density D y.1.val)^2 := by
  unfold triangle
  rw [←sum_filter,sum_const,nsmul_eq_mul,Fintype.card_subtype]

lemma kernel_total (D : ℕ) [NeZero D] :
    sqnorm ((fam D).kernel locate (horizon D)) =
    2 * ∑ i ∈ range D, (N D i:ℝ) * ((H D i:ℝ) * (density D i)^2) := by
  simp only [sqnorm,split_square,sum_add_distrib]
  rw [sum_comm (f:=fun x y : Vtx D => triangle x y),←two_mul]
  simp only [col_sq]
  rw [vertex_sum D (fun i => (Fintype.card (Up D i):ℝ) * (density D i)^2),
    sum_range_succ,top_none]
  simp only [nsmul_eq_mul,Nat.cast_zero,zero_mul,mul_zero,add_zero]
  congr 1
  exact sum_congr rfl fun i hi => by rw [card_up D i (mem_range.mp hi)]

omit [NeZero D] in
lemma row_cost {i : ℕ} (hi : i < D) :
    (N D i:ℝ) * ((H D i:ℝ) * (density D i)^2) =
    (1/(16:ℝ)^3) * (1/(b D i:ℝ)^2) := by
  have hb : 0 < (b D i:ℝ) := by exact_mod_cast b_pos _ _
  have hh : 0 < (H D i:ℝ) := by exact_mod_cast H_pos _ _
  rw [density,N_eq hi]
  push_cast
  field_simp

theorem trace_budget (D : ℕ) [NeZero D] :
    sqnorm ((fam D).kernel locate (horizon D)) ≤ (1/2:ℝ)^2 := by
  rw [kernel_total,sum_congr rfl (fun i hi => row_cost (mem_range.mp hi)),←mul_sum]
  linarith [inv_sq D]


lemma repeat_vertex (x : Vtx D) :
    (fam D).repeatBudget (horizon D) x ≤
      ((2 * (b D 0:ℝ)) + (2 * (b D 0:ℝ))^2) / (L D:ℝ)^2 := by
  have hf : (((fam D).fanOut x).card:ℝ) ≤ (L D:ℝ)*(2*(b D 0:ℝ)) := by
    exact_mod_cast fan_size x
  have hl : 0 < (L D:ℝ) := by exact_mod_cast L_pos D
  have ht : 0 < (horizon D:ℝ) := by exact_mod_cast T_pos (NeZero.pos D)
  rw [Layout.repeatBudget,card_S,Nat.cast_mul]
  calc
    _ ≤ (horizon D:ℝ)^3 * ((L D:ℝ)*(2*(b D 0:ℝ))) *
         (1 / ((L D:ℝ)*horizon D))^3 +
         (horizon D:ℝ)^4 * ((L D:ℝ)*(2*(b D 0:ℝ)))^2 *
         (1 / ((L D:ℝ)*horizon D))^4 := by
      gcongr
    _ = _ := by field_simp

theorem repeat_budget (D : ℕ) [NeZero D] :
    ∑ x, (fam D).repeatBudget (horizon D) x ≤ 1 := by
  refine (sum_le_sum (fun x _ => repeat_vertex x)).trans ?_
  rw [sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_mul,L,Nat.cast_pow]
  have hp : 0 < (P D:ℝ) := by exact_mod_cast P_pos _
  have h1 : 1 ≤ (b D 0:ℝ) := by exact_mod_cast b_pos D 0
  have h2 : 16 * (b D 0:ℝ)^2 ≤ (P D:ℝ) := by exact_mod_cast P_lower (NeZero.pos D)
  field_simp
  nlinarith
end Hidden.Family

/-! ## 20. Uniform edge streams, causal policies and offline optimum -/

namespace Hidden

/-- The edge index is only used to generate uniform inputs, not shown to the policy. -/
structure BaseGraph (V S : Type) where
  edge : S → Finset V
  distinct : Function.Injective edge
  endpoints : ∀ s, (edge s).card = 2

abbrev Policy (V : Type) (T : ℕ) := (Fin T → Finset V) → Fin T → V

variable {V S A R : Type} {T : ℕ}

def online (a : Policy V T) : Prop :=
  (∀ e, (∀ t, (e t).card = 2) → ∀ t, a e t ∈ e t) ∧
  ∀ e e' t, (∀ j, j ≤ t → e j = e' j) → a e t = a e' t

namespace BaseGraph
variable (G : BaseGraph V S)
def stream (z : Fin T → S) (t : Fin T) := G.edge (z t)

variable [Fintype V] [Nonempty V] [Fintype S]
def feasible (z : Fin T → S) := univ.filter fun f : Fin T → V => ∀ t, f t ∈ G.stream z t
omit [Nonempty V] [Fintype S] in
lemma feasible_ne (z : Fin T → S) : (G.feasible z).Nonempty := by
  have h (t : Fin T) : (G.stream z t).Nonempty :=
    card_pos.mp (by rw [stream, G.endpoints]; decide)
  exact ⟨fun t => (h t).choose,mem_filter.mpr ⟨mem_univ _,fun t => (h t).choose_spec⟩⟩

def OPT (T : ℕ) := mean fun z : Fin T → S =>
  (G.feasible z).inf' (G.feasible_ne z) maximum

def ALG [Fintype R] (q : R → ℝ) (a : R → Policy V T) :=
  mean fun z : Fin T → S => ∑ r, q r * maximum (a r (G.stream z))

lemma one_le_OPT [Nonempty S] (hT : 0 < T) : 1 ≤ G.OPT T := by
  have hg : ∀ f : Fin T → V, 1 ≤ maximum f := by
    intro f
    let i := (⟨0,hT⟩ : Fin T)
    have hl : 1 ≤ traffic f (f i) := by
      calc
        (1:ℝ) = flag (f i = f i) := (yes rfl).symm
        _ ≤ _ := single_le_sum (f:=fun t => flag (f t = f i)) (fun _ _ => flag_nn _) (mem_univ i)
    exact hl.trans (le_sup' (traffic f) (mem_univ _))
  rw [←mean_const (Ω:=Fin T → S) 1]
  exact mean_le fun z => le_inf' (G.feasible_ne z) maximum (fun f _ => hg f)
end BaseGraph

namespace Layout
variable (d : Layout V S A)
def labelled (g : Equiv.Perm V × (S → A)) (s : S) : Finset V :=
  {g.1 (d.src s), g.1 (d.child g.2 s)}

lemma lower (u : S → A) (s : S) : d.lv (d.child u s) < d.lv (d.src s) := by
  rw [child,d.level]; exact d.high _

lemma different (u : S → A) (s : S) : d.src s ≠ d.child u s :=
  fun h => (ne_of_lt (d.lower _ _)) (congrArg d.lv h.symm)

lemma two (g : Equiv.Perm V × (S → A)) (s : S) : (d.labelled g s).card = 2 :=
  card_pair (g.1.injective.ne (d.different g.2 s))

variable [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] in
lemma no_duplicates {slot : V × V → S} (hs : d.SlotMap slot)
    (g : Equiv.Perm V × (S → A)) : Function.Injective (d.labelled g) := by
  intro s r h
  have a : g.1 (d.src s) ∈ d.labelled g r := h ▸ mem_insert_self _ _
  have b : g.1 (d.child g.2 s) ∈ d.labelled g r := by rw [←h]; simp [labelled]
  simp only [labelled,mem_insert,mem_singleton,Equiv.apply_eq_iff_eq] at a b
  rcases a with a|a <;> rcases b with b|b
  · exact False.elim (d.different _ _ (a.trans b.symm))
  · exact d.simple hs g.2 (Prod.ext a b)
  · have h₁ := d.lower g.2 s
    rw [a,b] at h₁
    exact False.elim (not_lt_of_ge (d.lower g.2 r).le h₁)
  · exact False.elim (d.different _ _ (a.trans b.symm))

def graph {slot : V × V → S} (hs : d.SlotMap slot) (g : Equiv.Perm V × (S → A)) :
    BaseGraph V S where
  edge := d.labelled g
  distinct := d.no_duplicates hs g
  endpoints := d.two g

def induce (a : Policy V T) (w : World V S A T) (t : Fin T) := a (d.edge w) t
omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] in
lemma induced {a : Policy V T} (ha : online a) : d.Online (d.induce a) :=
  ⟨fun w => ha.1 _ (fun t => d.two (w.1,w.2.1) (w.2.2 t)),
   fun _ _ t h => ha.2 _ _ t h⟩

variable [Fintype V] [Nonempty V] [Fintype R]

theorem graph_gap {D : ℕ} (B : d.Budget D T)
    (q : R → ℝ) (hn : ∀ r, 0 ≤ q r) (hp : ∑ r, q r = 1)
    (a : R → Policy V T) (ha : ∀ r, online (a r)) :
    ∃ G : BaseGraph V S, (D:ℝ) / 56 * G.OPT T ≤ G.ALG q a := by
  obtain ⟨g,h⟩ := d.fixed_graph B q hn hp (fun r => d.induce (a r))
    (fun r => d.induced (ha r))
  exact ⟨d.graph B.simple g,h⟩
end Layout
end Hidden

/-! ## 21. Unconditional finite gap and asymptotic separation -/

namespace Hidden.Family

def budget (D : ℕ) [NeZero D] : (fam D).Budget D (horizon D) where
  slot := locate
  simple := locates D
  transposition := exchange
  horizon := T_pos (NeZero.pos D)
  major := many_hits
  exact := selected_hits
  cap := cap D
  incoming := cap_ok
  small := cap_product
  trace := trace_budget D
  repeats := repeat_budget D

lemma n_lower (D : ℕ) [NeZero D] : 2^D ≤ Fintype.card (Vtx D) := by
  have hp := P_lower (NeZero.pos D)
  rw [card_V]
  have hb : b D 0 = 2^D := by simp [b]
  rw [hb] at hp
  have hs : 2^D ≤ (2^D)^2 := Nat.le_pow (by decide)
  exact (hs.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<16)).trans hp)).trans
    (Nat.le_mul_of_pos_left _ (L_pos D))

theorem finite_gap (D : ℕ) [NeZero D] :
    2^D ≤ Fintype.card (Vtx D) ∧
    Fintype.card (Vtx D) ≤ 2^(21*D^2) ∧
    0 < horizon D ∧
    ∀ (R : Type) [Fintype R] (q : R → ℝ), (∀ r, 0 ≤ q r) → (∑ r, q r = 1) →
      ∀ a : R → Policy (Vtx D) (horizon D), (∀ r, online (a r)) →
      ∃ G : BaseGraph (Vtx D) (Slot D),
        (D:ℝ) / 56 * G.OPT (horizon D) ≤ G.ALG q a := by
  refine ⟨n_lower D,?_,T_pos (NeZero.pos D),?_⟩
  · rw [card_V]
    exact n_upper (NeZero.pos D)
  · intro R _ q hn hp a ha
    exact (fam D).graph_gap (budget D) q hn hp a ha

lemma loglog_size (k : ℕ) :
    Nat.log 2 (Nat.log 2 (Fintype.card (Vtx (2^k)))) ≤ 2*k+5 := by
  have hn : Fintype.card (Vtx (2^k)) ≤ 2^(2^(2*k+5)) := by
    rw [card_V]
    refine (n_upper (by positivity : 0 < 2^k)).trans (Nat.pow_le_pow_right (by omega) ?_)
    rw [pow_add, Nat.mul_comm 2 k, pow_mul]
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (by decide))
  have h := Nat.log_mono_right (b:=2) (Nat.log_mono_right (b:=2) hn)
  simpa only [Nat.log_pow (by decide : 1 < 2)] using h

lemma square_le_power (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

/-- No multiple of even one plus the binary iterated logarithm suffices at
    all large sizes. The distribution may be any mixture of causal policies. -/
theorem separation (C n₀ : ℕ) :
    ∃ D : ℕ, ∃ _ : NeZero D, n₀ ≤ Fintype.card (Vtx D) ∧ 0 < horizon D ∧
      ∀ (R : Type) [Fintype R] (q : R → ℝ), (∀ r, 0 ≤ q r) → (∑ r, q r = 1) →
      ∀ a : R → Policy (Vtx D) (horizon D), (∀ r, online (a r)) →
      ∃ G : BaseGraph (Vtx D) (Slot D),
        (C:ℝ) * (1 + (Nat.log 2 (Nat.log 2 (Fintype.card (Vtx D))):ℝ)) *
          G.OPT (horizon D) < G.ALG q a := by
  let k := n₀ + 200*C + 6
  let D := 2^k
  have hk : 6 ≤ k := by unfold k; omega
  have hD : 0 < D := by unfold D; positivity
  let _ : NeZero D := ⟨hD.ne'⟩
  have hkD : k < D := Nat.lt_two_pow_self
  have hDn : D < 2^D := Nat.lt_two_pow_self
  have hsize : n₀ ≤ Fintype.card (Vtx D) := by
    have hn := n_lower D
    have hk₀ : n₀ ≤ k := by unfold k; omega
    omega
  have ht := T_pos hD
  refine ⟨D,inferInstance,hsize,ht,?_⟩
  intro R _ q hn hp a ha
  obtain ⟨G,hg⟩ := (finite_gap D).2.2.2 R q hn hp a ha
  have hpower : C * (1 + Nat.log 2 (Nat.log 2 (Fintype.card (Vtx D)))) * 56 < D := by
    have hlog : 1 + Nat.log 2 (Nat.log 2 (Fintype.card (Vtx D))) ≤ 3*k := by
      have h : Nat.log 2 (Nat.log 2 (Fintype.card (Vtx D))) ≤ 2*k+5 := loglog_size k
      omega
    have hck : 168*C < k := by unfold k; omega
    calc
      _ ≤ C * (3*k) * 56 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog)
      _ = (168*C)*k := by ring
      _ < k*k := Nat.mul_lt_mul_of_pos_right hck (by omega)
      _ = k^2 := by ring
      _ ≤ D := square_le_power _ (by omega)
  have hratio : (C:ℝ) * (1 + (Nat.log 2 (Nat.log 2 (Fintype.card (Vtx D))):ℝ)) <
      (D:ℝ)/56 := (lt_div_iff₀ (by norm_num : (0:ℝ)<56)).mpr (by exact_mod_cast hpower)
  exact ⟨G,lt_of_lt_of_le
    (mul_lt_mul_of_pos_right hratio (lt_of_lt_of_le zero_lt_one (G.one_le_OPT ht))) hg⟩

end Hidden.Family

end
