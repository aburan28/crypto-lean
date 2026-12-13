/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Batteries.Data.BitVec.Lemmas
import CryptoDefs.Notions
import ConsistencyDefs.Circuits
import ConsistencyDefs.Classes
import ConsistencyDefs.Guests
import ConsistencyDefs.Strings
import ConsistencyDefs.Turing
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # The proved statements of the `lattices` challenge sheet, as a companion module

This file is derived from `Challenge/Machine.lean` of `anthropics/formal-math` (project `lattices`,
commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, Apache-2.0): it keeps the statements that were proved
on 2026-12-04, under the same names, with their proofs, and the private helper lemmas those proofs use.
The statements still unproved on the sheet are not restated here; in particular nothing in this file
approaches `Machine.BQP ⊆ Machine.P`, which is an open problem.

The imported files hold definitions only: those of `CryptoDefs/` and `ConsistencyDefs/`, plus Mathlib.
Nothing is imported from the lattices `proof/` library, and the `Challenge` module itself, whose remaining
statements are unproved, is not imported. -/

/-! ## The machine computes the functions that Turing machines compute -/

namespace Crypto.Complexity

/-! ### A Turing machine follows a classical program without oracles, for any time and space -/

section
variable {P : Prog Empty Empty}


end

/-! ### Polynomial time and space -/


end Crypto.Complexity

/-! ## The classes of the machine are those of Turing machines and circuits

Explicit bounds on the overhead, for every running time, are in `turing_simulates_machine` and
`circuits_simulate_machine`. -/

namespace Crypto.Complexity

variable {k : Model} {p : ℝ} {L : Language Bool}

/-! ### Against Turing machines and circuits -/


/-! ### The error does not matter -/


/-! ### Inclusions -/

/-- P ⊆ BPP. -/
theorem P_subset_BPP : Machine.P ⊆ Machine.BPP := fun _ h =>
  have ⟨P, c, a, s⟩ := h
  ⟨P, c, a, s.uses, fun n x => (show (2 / 3 : ℝ) ≤ 1 by norm_num).trans (s.success n x)⟩

/-- BPP ⊆ BQP. -/
theorem BPP_subset_BQP : Machine.BPP ⊆ Machine.BQP := fun _ h =>
  have ⟨P, c, _, s⟩ := h
  ⟨P, c, trivial, s⟩

/-! ### Space is at most time

From the definitions of `CryptoDefs` alone. A transition of the machine raises the *potential* of its control, the
footprint `Control.fp` and the words that the return of each frame of the stack still writes, by at most its cost,
whatever the control: a call of a text pays for those words in `entryCost`, and the return writes them as its frame
leaves. So a branch of `exec` peaks at the footprint of its start plus its own steps, and the space that a run
reports is at most its cost. -/

section
open Crypto Crypto.Prog

/-! #### Words, weights and writes -/

private theorem log2_eq_size_sub_one (v : ℕ) : v.log2 = v.size - 1 := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp [Nat.log2]
  · have h1 : v.size ≤ v.log2 + 1 := Nat.size_le.2 Nat.lt_log2_self
    have h2 : v.log2 < v.size := Nat.lt_size.2 (Nat.log2_self_le (Nat.ne_of_gt hv))
    omega

private theorem wt_eq_log2 (a : ℕ) : wt a = a.log2 / 64 + 1 := by
  simp only [wt, bitLen, words, wordBits]; omega

/-- A natural weighs at most `k` words exactly when it is below `2 ^ (64 k)`, `k` not being 0. -/
private theorem wt_le_iff {a k : ℕ} : wt a ≤ k ↔ 0 < k ∧ a < 2 ^ (64 * k) := by
  have := log2_eq_size_sub_one a
  rw [← Nat.size_le, wt_eq_log2]; omega

private theorem one_le_wt (a : ℕ) : 1 ≤ wt a := (wt_le_iff.1 le_rfl).1

/-- A natural of `k` words, not zero, weighs at most `k` words. -/
private theorem wt_le_of_lt_pow {a k : ℕ} (ha : a ≠ 0) (h : a < 2 ^ (64 * k)) : wt a ≤ k :=
  wt_le_iff.2 ⟨Nat.pos_of_ne_zero fun hk => ha (by rw [hk] at h; exact (by simpa using h : a = 0)), h⟩

/-- Adding a word adds at most one to the weight. -/
private theorem wt_add_le_succ (a : ℕ) {w : ℕ} (hw : w < 2 ^ 64) : wt (a + w) ≤ wt a + 1 := by
  obtain ⟨pos, lt⟩ := wt_le_iff.1 (le_refl (wt a))
  refine wt_le_iff.2 ⟨Nat.succ_pos _, ?_⟩
  rw [Nat.mul_succ, Nat.pow_add]
  calc a + w < (a + 1) * (w + 1) := by
          have h : (a + 1) * (w + 1) = a * w + a + w + 1 := by ring
          omega
    _ ≤ 2 ^ (64 * wt a) * 2 ^ 64 := Nat.mul_le_mul (Nat.succ_le_of_lt lt) (Nat.succ_le_of_lt hw)

/-- Below `2⁶⁴` a natural weighs one word. -/
private theorem wt_eq_one {a : ℕ} (h : a < 2 ^ 64) : wt a = 1 :=
  (wt_le_iff.2 ⟨Nat.one_pos, h⟩).antisymm (one_le_wt a)

/-- More is not lighter. -/
private theorem wt_mono {a b : ℕ} (h : a ≤ b) : wt a ≤ wt b :=
  wt_le_iff.2 ((wt_le_iff.1 le_rfl).imp_right h.trans_lt)

private theorem length_toWords {n : ℕ} (x : BitVec n) : (toWords x).length = words n := by
  simp [toWords]

private theorem length_readWords (f : ℕ → Word) (v n : ℕ) : (readWords f v n).length = n := by simp [readWords]

private theorem words_mul_64 (L : ℕ) : words (64 * L) = L := by simp only [words, wordBits]; omega

private theorem words_zero : words 0 = 0 := by simp only [words, wordBits]

/-- `l` words spell a number below `2 ^ (64 l)`. -/
private theorem wordsNum_lt : ∀ ws : List Word, wordsNum ws < 2 ^ (64 * ws.length)
  | [] => Nat.one_pos
  | w :: ws => by
    rw [wordsNum, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.add_comm]
    have h := Nat.mul_le_mul_left (2 ^ 64)
      (show wordsNum ws + 1 ≤ 2 ^ (64 * ws.length) from by have := wordsNum_lt ws; omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    have hw : w.toNat < 2 ^ 64 := by simpa only [wordBits] using w.isLt
    simp only [wordBits]
    omega

/-- A write, pointwise. -/
private theorem writeAt_getD {α : Type} (f : ℕ → α) (d : ℕ) (ws : List α) (i : ℕ) :
    writeAt f d ws i = if d ≤ i then ws.getD (i - d) (f i) else f i := by
  unfold writeAt
  split
  · simp [List.getD_eq_getElem?_getD]
  · rfl

/-- A word written at its own address. -/
private theorem writeAt_single_self {α : Type} (f : ℕ → α) (d : ℕ) (w : α) :
    writeAt f d [w] d = w := by
  simp [writeAt_getD]

/-- The empty write. -/
private theorem writeAt_nil {α : Type} (f : ℕ → α) (d : ℕ) : writeAt f d [] = f := by
  funext i; simp [writeAt_getD]

/-- A word written elsewhere. -/
private theorem writeAt_single_ne {α : Type} (f : ℕ → α) {d i : ℕ} (h : i ≠ d) (w : α) :
    writeAt f d [w] i = f i := by
  simp only [writeAt_getD]
  split
  · next h1 =>
    rw [show i - d = (i - d - 1) + 1 from by omega]
    rw [List.getD_cons_succ]
    rw [List.getD_nil]
  · rfl

/-- Writing below or above a region leaves it alone. -/
private theorem writeAt_outside {α : Type} (f : ℕ → α) (d : ℕ) (ws : List α) {i : ℕ}
    (hi : i < d ∨ d + ws.length ≤ i) : writeAt f d ws i = f i := by
  simp only [writeAt_getD]
  split
  · next h1 =>
    exact List.getD_eq_default _ _ (by rcases hi with h | h <;> omega)
  · rfl

/-- Writing a list is writing its head, then the rest one further. -/
private theorem writeAt_cons {α : Type} (f : ℕ → α) (d : ℕ) (w : α) (ws : List α) :
    writeAt f d (w :: ws) = writeAt (writeAt f d [w]) (d + 1) ws := by
  funext i
  simp only [writeAt_getD]
  by_cases h1 : d ≤ i
  · rw [ite_eq_left h1]
    by_cases h2 : d + 1 ≤ i
    · rw [ite_eq_left h2]
      rw [show i - d = i - d - 1 + 1 from by omega]
      rw [List.getD_cons_succ]
      rw [show i - d - 1 = i - (d + 1) from by omega]
      refine congrArg (ws.getD (i - (d + 1))) ?_
      rw [ite_eq_left h1, List.getD_cons_succ, List.getD_nil]
    · rw [ite_eq_right h2]
      rw [show i - d = 0 from by omega]
      rw [List.getD_cons_zero]
      rw [ite_eq_left h1, List.getD_cons_zero]
  · rw [ite_eq_right h1, ite_eq_right (show ¬ d + 1 ≤ i from by omega), ite_eq_right h1]

/-! #### Sets and finite sums under a change of finitely many values -/

/-- Sets that agree outside `A` differ in size by at most the size of `A`. -/
private theorem ncard_changes_le {p q : ℕ → Prop} (A : Finset ℕ) (h : ∀ a ∉ A, p a ↔ q a) :
    {a | p a}.ncard ≤ {a | q a}.ncard + A.card := by
  by_cases hfin : {a | q a}.Finite
  · refine (Set.ncard_le_ncard (fun a ha => ?_) (hfin.union A.finite_toSet)).trans
      ((Set.ncard_union_le _ _).trans_eq (by rw [Set.ncard_coe_finset]))
    exact (em (a ∈ A)).symm.imp_left fun hA => (h a hA).1 ha
  · have : {a | p a}.Infinite := Set.Infinite.mono (s := {a | q a} \ (A : Set ℕ))
      (fun a ⟨ha, hA⟩ => (h a hA).2 ha) ((Set.not_finite.1 hfin).sdiff A.finite_toSet)
    rw [this.ncard]; exact Nat.zero_le _

/-- Raising `f` on a finite set `A`, by at most `c a` at each `a ∈ A`, raises its sum by at most `∑ c`. -/
private theorem finsum_changes_le {f g : ℕ → ℕ} (A : Finset ℕ) {c : ℕ → ℕ} (hg : ∀ i ∉ A, g i = f i)
    (hA : ∀ a ∈ A, g a ≤ f a + c a) : ∑ᶠ i, g i ≤ (∑ᶠ i, f i) + ∑ a ∈ A, c a := by
  by_cases hf : f.support.Finite
  · have sub : g.support ⊆ ↑(hf.toFinset ∪ A) := fun i hi => by
      by_cases h : i ∈ A <;> simp_all
    rw [finsum_eq_sum_of_support_subset g sub,
      finsum_eq_sum_of_support_subset f (s := hf.toFinset ∪ A) (by simp)]
    refine (Finset.sum_le_sum (g := fun i => f i + if i ∈ A then c i else 0) fun i _ => ?_).trans_eq
      (by simp [Finset.sum_add_distrib])
    split
    exacts [hA i ‹_›, (hg i ‹_›).le]
  · rw [finsum_of_infinite_support
      (((Set.not_finite.1 hf).sdiff A.finite_toSet).mono fun i hi e => hi.1 ((hg i hi.2).symm.trans e))]
    exact Nat.zero_le _

/-! #### The footprint of a store -/

/-- A data register takes one word. -/
private theorem fp_regs (C : Store) (d : ℕ) (w : Word) :
    Store.fp { C with regs := writeAt C.regs d [w] } ≤ C.fp + 1 := by
  have := ncard_changes_le (p := fun i => writeAt C.regs d [w] i ≠ 0) (q := fun i => C.regs i ≠ 0) {d}
    fun i hi => by rw [writeAt_single_ne _ (by simpa using hi)]
  simp only [Store.fp, Finset.card_singleton] at *
  omega

/-- A write takes at most as many words as it writes. -/
private theorem fp_mem (C : Store) (v : ℕ) (ws : List Word) :
    Store.fp { C with mem := writeAt C.mem v ws } ≤ C.fp + ws.length := by
  have := ncard_changes_le (p := fun i => writeAt C.mem v ws i ≠ C.input i)
    (q := fun i => C.mem i ≠ C.input i) (.Ico v (v + ws.length))
    fun i hi => by rw [writeAt_outside _ _ _ (by simp at hi; omega)]
  simp only [Store.fp, Nat.card_Ico] at *
  omega

/-- An address register grows from its weight to that of the new value. -/
private theorem fp_areg (C : Store) (r v c : ℕ)
    (h : v ≠ 0 → wt v ≤ (if C.aregs r ≠ 0 then wt (C.aregs r) else 0) + c) :
    Store.fp { C with aregs := writeAt C.aregs r [v] } ≤ C.fp + c := by
  let φ (f : ℕ → ℕ) (j : ℕ) : ℕ := if f j ≠ 0 then wt (f j) else 0
  have := finsum_changes_le (f := φ C.aregs) (g := φ (writeAt C.aregs r [v])) {r} (c := fun _ => c)
    (fun j hj => by simp only [φ, writeAt_single_ne _ (mt Finset.mem_singleton.2 hj)])
    (by simp only [φ, Finset.mem_singleton, forall_eq, writeAt_single_self]
        split
        exacts [h ‹_›, Nat.zero_le _])
  simp only [Store.fp, φ, Finset.sum_singleton] at *
  omega

/-- A list of values into address registers takes their weight. -/
private theorem fp_aregs (C : Store) (vs : List ℕ) (r : ℕ) :
    Store.fp { C with aregs := writeAt C.aregs r vs } ≤ C.fp + (vs.map wt).sum := by
  induction vs generalizing C r with
  | nil =>
    rw [writeAt_nil]
    exact Nat.le_add_right _ _
  | cons v vs ih =>
    have := ih { C with aregs := writeAt C.aregs r [v] } (r + 1)
    have := fp_areg C r v (wt v) fun _ => Nat.le_add_left ..
    rw [writeAt_cons, List.map_cons, List.sum_cons]
    dsimp only at *
    omega

/-- A store instruction pays for what it adds. -/
private theorem fp_act (C : Store) (u : Atom) : (u.act C).fp ≤ C.fp + u.cost C := by
  cases u <;> simp only [Atom.act, Atom.cost]
  case aset r d => exact fp_areg _ _ _ _ fun _ => by rw [wt_eq_one (C.regs d).isLt]; omega
  case aadd r d =>
    refine fp_areg _ _ _ _ fun _ => ?_
    split
    · exact wt_add_le_succ _ (C.regs d).isLt
    · next h => rw [not_not.1 h, Nat.zero_add, wt_eq_one (C.regs d).isLt]
  case asub r d =>
    exact fp_areg _ _ _ _ fun h => by
      rw [ite_eq_left (by omega)]
      exact le_add_right (wt_mono (Nat.sub_le ..))
  case acopy => exact fp_areg _ _ _ _ fun _ => Nat.le_add_left ..
  case ald r p l =>
    refine fp_areg _ _ _ _ fun h => (wt_le_of_lt_pow h (wordsNum_lt _)).trans ?_
    rw [length_readWords]; omega
  case st => exact fp_mem ..
  all_goals exact fp_regs ..

/-- A store that holds what it was given is free. -/
private theorem fp_zero (μ : ℕ → Word) : Store.fp { mem := μ, input := μ } = 0 := by
  simp [Store.fp]

/-- A run's start costs its parameters. -/
private theorem fp_start (ps : List ℕ) (input : List Word) : (Store.start ps input).fp ≤ (ps.map wt).sum :=
  (fp_aregs { mem := writeAt (fun _ => 0) 0 input, input := writeAt (fun _ => 0) 0 input } ps 1).trans_eq
    (by rw [fp_zero, Nat.zero_add])

/-- A guest's start costs its input and its parameter. -/
private theorem fp_guest (C : Store) (v ℓ lv : ℕ) : (C.guest v ℓ lv).fp ≤ ℓ + wt lv := by
  have h0 : Store.fp { mem := (fun _ => 0 : ℕ → Word), input := fun _ => 0 } = 0 := fp_zero _
  have h2 := fp_mem (C := { mem := fun _ => 0, input := fun _ => 0 }) 0 (readWords C.mem v ℓ)
  rw [length_readWords, h0, Nat.zero_add] at h2
  have h1 := fp_aregs (C := ({ mem := fun _ => 0, input := fun _ => 0 } : Store).write 0
    (readWords C.mem v ℓ)) [lv] 1
  exact h1.trans (Nat.add_le_add_right h2 _)

/-! #### The potential of a control -/

/-- The footprint, and the words that the return of each frame on the stack will write. -/
private noncomputable def pot {Ω Ξ χ : Type} (c : Control Ω Ξ χ) : ℕ :=
  c.fp + (c.stack.map fun p => words p.bits).sum

/-- The potential is at least the footprint. -/
private theorem fp_le_pot {Ω Ξ χ : Type} (c : Control Ω Ξ χ) : c.fp ≤ pot c := le_add_right le_rfl

/-- Replacing a store adds at most the new one. -/
private theorem sum_set_fp_le : ∀ (l : List Store) (i : ℕ) (x : Store),
    ((l.set i x).map Store.fp).sum + (l.getD i {}).fp ≤ (l.map Store.fp).sum + x.fp := by
  intro l
  induction l with
  | nil =>
    intro i x
    simp [Store.fp]
  | cons b l ih =>
    intro i x
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getD_cons_zero]
      omega
    | succ i =>
      have := ih i x
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getD_cons_succ] at *
      omega

/-- Fewer stores are not larger. -/
private theorem sum_take_fp_le : ∀ (k : ℕ) (l : List Store), ((l.take k).map Store.fp).sum ≤ (l.map Store.fp).sum := by
  intro k
  induction k with
  | zero => intro l; simp
  | succ k ih =>
    intro l
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left (ih l) _

/-- Changing every store by at most `k` adds at most `k`. -/
private theorem sum_modify_fp_le : ∀ (l : List Store) (i : ℕ) (g : Store → Store) (k : ℕ),
    (∀ s, (g s).fp ≤ s.fp + k) → ((l.modify i g).map Store.fp).sum ≤ (l.map Store.fp).sum + k := by
  intro l
  induction l with
  | nil => intro i g k h; simp
  | cons b l ih =>
    intro i g k h
    cases i with
    | zero =>
      have e : (b :: l).modify 0 g = g b :: l := rfl
      rw [e, List.map_cons, List.sum_cons]
      have := h b
      simp only [List.map_cons, List.sum_cons] at *
      omega
    | succ i =>
      have e : (b :: l).modify (i + 1) g = b :: l.modify i g := rfl
      rw [e, List.map_cons, List.sum_cons]
      have := ih i g k h
      simp only [List.map_cons, List.sum_cons] at *
      omega

/-- Going on with a store that is `k` larger adds at most `k`. -/
private theorem pot_advance_le {Ω Ξ χ : Type} (c : Control Ω Ξ χ) (C : Store) {k : ℕ} (t : ℕ)
    (h : C.fp ≤ c.C.fp + k) : pot (c.advance C t) ≤ pot c + k := by
  have := sum_set_fp_le c.stores c.a.store C
  simp only [Control.advance, pot, Control.fp, Control.C] at *
  omega

/-- A call adds the words of its result, its new stores, its qubits and its record. -/
private theorem pot_push_le {Ω Ξ χ : Type} (c : Control Ω Ξ χ) (h : Act Ω Ξ) (dst bits : ℕ) (new : List Store)
    (qubits record : ℕ) :
    pot (c.push h dst bits new qubits record) ≤ pot c + words bits + (new.map Store.fp).sum + qubits + record := by
  simp only [Control.push, pot, Control.fp, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

/-- A write into a store adds at most the words written. -/
private theorem pot_write_le {Ω Ξ χ : Type} (c : Control Ω Ξ χ) (i buf : ℕ) (ws : List Word) :
    pot (c.write i buf ws) ≤ pot c + ws.length := by
  have := sum_modify_fp_le c.stores i (fun s => s.write buf ws) ws.length (fun s => fp_mem s buf ws)
  simp only [Control.write, pot, Control.fp] at *
  omega

/-- A return adds nothing: its frame owed at least the words of its result. -/
private theorem pot_pop_le {Ω Ξ χ : Type} (c : Control Ω Ξ χ) (p : StackFrame Ω Ξ) {st} (hst : c.stack = p :: st) :
    pot (c.pop p) ≤ pot c := by
  have hl : (toWords (readBits c.C.mem (c.C.aregs 0) p.bits)).length = words p.bits := length_toWords _
  have ht := sum_take_fp_le (c.stores.length - p.stores) c.stores
  simp only [Control.pop]
  -- the control that the return goes back to
  have hb : ∃ b : Control Ω Ξ χ, b = Control.mk p.caller c.stack.tail
      (c.stores.take (c.stores.length - p.stores)) c.side := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hb
  rw [← hb]
  have hs := sum_set_fp_le b.stores b.a.store (b.C.write p.dst (toWords (readBits c.C.mem (c.C.aregs 0) p.bits)))
  have hw : (b.C.write p.dst (toWords (readBits c.C.mem (c.C.aregs 0) p.bits))).fp ≤
      b.C.fp + (toWords (readBits c.C.mem (c.C.aregs 0) p.bits)).length :=
    fp_mem b.C p.dst _
  have hA := pot_advance_le b _ (b.a.pc + 1) hw
  rw [hb] at hs hw hA ⊢
  simp only [pot, Control.fp, Control.C, Control.advance, Store.write] at *
  simp only [hst, List.tail_cons, List.map_cons, List.sum_cons] at *
  omega


/-! #### A step, a run -/

/-- A step takes no space and raises the potential by at most its cost. -/
private theorem step_pot_le {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) (c : Control Ω Ξ (Transcript ar)) (K : QBank)
    {r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ} (hr : r ∈ step ar O R ⟨c, K⟩) :
    r.2.space ≤ c.fp ∧ pot r.1.toControl ≤ pot c + r.2.own := by
  simp only [step] at hr
  generalize hi : c.a.prog.at? c.a.pc = i at hr
  cases i with
  | none =>
    simp only [ret] at hr
    generalize hs : c.stack = stk at hr
    cases stk with
    | nil =>
      rcases List.mem_singleton.1 hr with rfl
      exact ⟨by simp, by simp [pot]⟩
    | cons p st =>
      rcases List.mem_singleton.1 hr with rfl
      refine ⟨by simp, ?_⟩
      refine (pot_pop_le c p hs).trans ?_
      omega
  | some instr =>
    cases instr with
    | atom u =>
      simp only [atomEffect] at hr
      rcases List.mem_singleton.1 hr with rfl
      exact ⟨by simp, pot_advance_le c _ _ (fp_act c.C u)⟩
    | aje r r' t =>
      dsimp only at hr
      rcases List.mem_singleton.1 hr with rfl
      exact ⟨by simp, pot_advance_le c _ _ (Nat.le_add_right _ 1)⟩
    | call cl r =>
      cases cl with
      | name o =>
        simp only [call] at hr
        generalize he : c.a.names o = e at hr
        cases e with
        | oracle o' =>
          dsimp only at hr
          rcases List.mem_singleton.1 hr with rfl
          refine ⟨by simp, ?_⟩
          refine (pot_advance_le c _ (c.a.pc + 1) (fp_mem c.C _ (toWords (O o' c.side
            (readBits c.C.mem (c.C.aregs r) (ar.inLen o')))))).trans ?_
          rw [length_toWords]
          simp only [callCost]
          omega
        | code h buf m n =>
          dsimp only at hr
          rcases List.mem_singleton.1 hr with rfl
          refine ⟨by simp, ?_⟩
          refine (pot_write_le (c.push h (c.C.aregs r + words m) n) _ _ _).trans ?_
          rw [length_toWords]
          have := pot_push_le c h (c.C.aregs r + words m) n [] 0 1
          simp only [List.map_nil, List.sum_nil] at this
          show pot (c.push h (c.C.aregs r + words m) n [] 0 1) + words m ≤ pot c + (words m + words n + 1)
          omega
      | text wid emb A h hq fr =>
        dsimp only at hr
        rcases List.mem_singleton.1 hr with rfl
        refine ⟨by simp, ?_⟩
        refine (pot_push_le c _ _ _ _ _ _).trans ?_
        simp only [entryCost, words_mul_64, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
        have := fp_guest c.C (c.C.aregs r) (c.C.aregs fr.ℓ) (c.C.aregs fr.lv)
        omega
    | qgate g rs =>
      simp only [qgateEffect] at hr
      generalize hq : qubits c.a.win c.a.w K.W g.numQubits (fun j => c.C.aregs (rs j)) = qo at hr
      cases qo with
      | some q =>
        dsimp only at hr
        rcases List.mem_singleton.1 hr with rfl
        exact ⟨by simp, pot_advance_le c _ _ (Nat.le_add_right _ 1)⟩
      | none =>
        dsimp only at hr
        rcases List.mem_singleton.1 hr with rfl
        exact ⟨by simp, pot_advance_le c _ _ (Nat.le_add_right _ 1)⟩
    | measure d r =>
      simp only [measureEffect] at hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
      generalize hq : qubits c.a.win c.a.w K.W 1 (fun _ => c.C.aregs r) = qo at ha
      cases qo with
      | some q =>
        dsimp only at ha
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
        exact ⟨by simp, pot_advance_le c _ _ (fp_regs c.C d _)⟩
      | none =>
        dsimp only at ha
        rcases List.mem_singleton.1 ha with rfl
        exact ⟨by simp, pot_advance_le c _ _ (fp_regs c.C d _)⟩
    | qcall o r =>
      simp only [qcall] at hr
      generalize he : c.a.qnames o = e at hr
      cases e with
      | oracle o' =>
        dsimp only at hr
        split at hr
        · rcases List.mem_singleton.1 hr with rfl
          exact ⟨by simp, pot_advance_le c _ _ (Nat.le_add_right c.C.fp _)⟩
        · rcases List.mem_singleton.1 hr with rfl
          exact ⟨by simp, pot_advance_le c _ _ (Nat.le_add_right c.C.fp _)⟩
      | code h _ m n =>
        dsimp only at hr
        rcases List.mem_singleton.1 hr with rfl
        refine ⟨by simp, ?_⟩
        split
        · refine (pot_push_le c _ _ _ _ _ _).trans ?_
          simp only [List.map_nil, List.sum_nil, words_zero]
          omega
        · refine (pot_advance_le c _ _ (Nat.le_add_right _ 1)).trans ?_
          show pot c + 1 ≤ pot c + (words m + words n + 1)
          omega
    | jmp t =>
      dsimp only at hr
      rcases List.mem_singleton.1 hr with rfl
      exact ⟨by simp, pot_advance_le c _ _ (Nat.le_add_right _ 1)⟩
    | jz d t =>
      dsimp only at hr
      rcases List.mem_singleton.1 hr with rfl
      exact ⟨by simp, pot_advance_le c _ _ (Nat.le_add_right _ 1)⟩

/-- On every branch, the peak space is at most the potential of the start and the steps. -/
private theorem exec_pot_le {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) : ∀ (fuel : ℕ) (c : Control Ω Ξ (Transcript ar)) (K : QBank),
      ∀ r ∈ exec ar O R fuel ⟨c, K⟩, r.2.space ≤ pot c + r.2.own := by
  intro fuel
  induction fuel with
  | zero =>
    intro c K r hr
    rcases List.mem_singleton.1 hr with rfl
    exact fp_le_pot c
  | succ fuel ih =>
    intro c K r hr
    obtain ⟨first, hfirst, hmem⟩ := List.mem_flatMap.1 hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hmem
    obtain ⟨hs, hp⟩ := step_pot_le O R c K hfirst
    have hrest := ih first.1.toControl first.1.bank r' hr'
    have hfp := fp_le_pot c
    show max (max c.fp first.2.space) r'.2.space ≤ pot c + (0 + first.2.own + r'.2.own)
    omega

/-- From a run's start, whose stack is empty: the footprint of the start and the steps. -/
private theorem exec_space_le_fp {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) (P : Prog Ω Ξ) (ps : List ℕ) (T : ℕ) (input : List Word) :
    ∀ r ∈ exec ar O R T (Cfg.start P ps input []), r.2.space ≤ (Store.start ps input).fp + r.2.own := by
  intro r hr
  have h := exec_pot_le O R T (Cfg.start P ps input [] : Cfg Ω Ξ (Transcript ar)).toControl
    (Cfg.start P ps input [] : Cfg Ω Ξ (Transcript ar)).bank r hr
  have e : pot (Cfg.start P ps input [] : Cfg Ω Ξ (Transcript ar)).toControl = (Store.start ps input).fp := by
    simp [pot, Control.fp]
  rw [e] at h
  exact h

/-- On every branch, halted or not, the space is at most the cost. -/
private theorem space_le_cost_of_run {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar}
    {R : QOracle ar} (P : Prog Ω Ξ) (ps : List ℕ) (T : ℕ) (input : List Word) (m : ℕ) :
    ∀ r ∈ P.run ar O R ps T input m, r.space ≤ r.cost := by
  intro r hr
  obtain ⟨r, hmem, rfl⟩ := List.mem_map.1 hr
  have h := exec_space_le_fp O R P ps T input r hmem
  have hfp := fp_start ps input
  show P.length + r.2.space ≤ P.length + (ps.map wt).sum + r.2.own
  omega

end

/-- Polynomial time lies in polynomial space, for the same programs and the same error. -/
theorem polyTime_subset_polySpace : PolyTime k p ⊆ PolySpace k p := by
  intro K hK
  simp only [PolyTime, PolySpace, Set.mem_ofPred_eq, SolvedBy, SolvedInSpace] at hK ⊢
  obtain ⟨P, c, a, s⟩ := hK
  refine ⟨P, c, poly c, a, ⟨fun n => ⟨(s.uses n).qubits, fun O R input r hr => ?_⟩, s.success⟩⟩
  have hh := (s.uses n).halts O R input r hr
  exact ⟨hh.1, hh.2.1, Nat.cast_le.2 ((space_le_cost_of_run P _ _ _ _ r hr).trans hh.2.1), hh.2.2.2.1, hh.2.2.2.2⟩

/-- P ⊆ PSPACE. -/
theorem P_subset_PSPACE : Machine.P ⊆ Machine.PSPACE := polyTime_subset_polySpace

end Crypto.Complexity

/-! ## The classes relative to a language -/

namespace Crypto.Complexity

open Machine

variable {k : Model} {p : ℝ} {K L : Language Bool}

/-! ### The two forms -/


/-- Bounds that hold whatever the oracle answers hold when it answers for `L`. -/
theorem PolyTime.onAllAnswers_subset_onTrueAnswers :
    PolyTime k p (.onAllAnswers L) ⊆ PolyTime k p (.onTrueAnswers L) := fun _ ⟨d, h⟩ =>
  have ⟨P, c, a, s⟩ := h
  ⟨d, P, c, a, s.success⟩


/-- Bounds that hold whatever the oracle answers hold when it answers for `L`. -/
theorem PolySpace.onAllAnswers_subset_onTrueAnswers :
    PolySpace k p (.onAllAnswers L) ⊆ PolySpace k p (.onTrueAnswers L) := fun _ ⟨d, h⟩ =>
  have ⟨P, c, T, a, s⟩ := h
  ⟨d, P, c, a, fun n x => ⟨T n, s.success n x,
    fun _ r hr => Nat.cast_le.1 ((s.uses n).halts _ _ _ r hr).2.2.1⟩⟩

/-! ### An oracle from the class does not help -/


/-! ### The same as unions -/


/-! ### Complements -/


/-! ### The oracle is of use -/

/-- Binary digits that end with a 1 are those of their number. -/
private theorem bits_append_true (x : List Bool) :
    (BitVec.ofBoolListLE (x ++ [true])).toNat.bits = x ++ [true] := by
  induction x with
  | nil => simp [BitVec.ofBoolListLE]
  | cons b x ih =>
    rw [List.cons_append, BitVec.ofBoolListLE, BitVec.toNat_concat, Nat.mul_comm, ← Nat.bit_val,
      Nat.bits_append_bit _ _ fun h => by simp [h] at ih, ih]

/-- Every string shorter than the width of a query can be asked. -/
theorem exists_spelled {w : ℕ} {x : List Bool} (h : x.length < w) : ∃ q : BitVec w, spelled q = x := by
  refine ⟨(BitVec.ofBoolListLE (x ++ [true])).setWidth w, ?_⟩
  show ((BitVec.ofBoolListLE (x ++ [true])).setWidth w).toNat.bits.dropLast = x
  rw [BitVec.toNat_setWidth_of_le (by simpa), bits_append_true, List.dropLast_concat]


end Crypto.Complexity

/-! ## Uniform families of circuits follow programs without oracles -/

namespace Crypto.Complexity

/-! The gates are unitary, and an injective placement of a unitary is unitary -/

private theorem sum_bv1 {M : Type} [AddCommMonoid M] (f : BitVec 1 → M) : ∑ x, f x = f 0#1 + f 1#1 := by
  rw [show (Finset.univ : Finset (BitVec 1)) = {0#1, 1#1} by decide, Finset.sum_pair (by decide)]

private theorem inv_sqrt_two_mul_self : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

/-- An involution's permutation matrix is Hermitian. -/
private theorem classicalU_selfAdjoint {n : ℕ} (π : BitVec n → BitVec n) (h : ∀ v, π (π v) = v) :
    star (classicalU π) = classicalU π := by
  ext u v
  simp only [Matrix.star_apply, classicalU, Matrix.of_apply, apply_ite (f := star), star_one, star_zero]
  exact if_congr ⟨fun e => by rw [e, h], fun e => by rw [e, h]⟩ rfl rfl

/-- `|a⟩ ↦ |π a⟩` for an involution `π` is unitary. -/
private theorem classicalU_mem_unitaryGroup {n : ℕ} (π : BitVec n → BitVec n) (h : ∀ v, π (π v) = v) :
    classicalU π ∈ Matrix.unitaryGroup (BitVec n) ℂ := by
  have hinj : Function.Injective π := Function.LeftInverse.injective h
  rw [Matrix.mem_unitaryGroup_iff', classicalU_selfAdjoint π h]
  ext u v
  simp only [Matrix.mul_apply, classicalU, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π u) (fun z _ hz => by
      have huz : u ≠ π z := fun e => hz (by rw [e, h])
      simp only [ite_eq_right huz, zero_mul])
    (fun hm => absurd (Finset.mem_univ _) hm)]
  have hu : u = π (π u) := (h u).symm
  rw [ite_eq_left hu, one_mul]
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · have hne : π u ≠ π v := fun e => huv (hinj e)
    rw [ite_eq_right hne, ite_eq_right huv]

/-- Each gate is unitary. -/
private theorem gate_mat_unitary (g : Gate) : star g.mat * g.mat = 1 := by
  cases g with
  | x | cnot | ccx => exact Matrix.mem_unitaryGroup_iff'.1 (classicalU_mem_unitaryGroup _ (by decide))
  | h =>
    ext u v
    have h2 := inv_sqrt_two_mul_self
    rcases u.eq_zero_or_eq_one with rfl | rfl <;> rcases v.eq_zero_or_eq_one with rfl | rfl <;>
      rw [Matrix.mul_apply, sum_bv1] <;> simp +decide [Gate.mat, h2] <;> norm_num
  | s =>
    ext u v
    rcases u.eq_zero_or_eq_one with rfl | rfl <;> rcases v.eq_zero_or_eq_one with rfl | rfl <;>
      simp +decide [Gate.mat, Matrix.mul_apply]
  | t =>
    ext u v
    rcases u.eq_zero_or_eq_one with rfl | rfl <;> rcases v.eq_zero_or_eq_one with rfl | rfl <;>
      simp +decide [Gate.mat, Matrix.mul_apply, Complex.ext_iff]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem pick_xor {n k : ℕ} (q : Fin k → Fin n) (a b : BitVec n) : pick q (a ^^^ b) = pick q a ^^^ pick q b := by
  ext j hj
  simp [pick]

private theorem pick_spread {n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q) (w : BitVec k) :
    pick q (spread q w) = w := by
  ext j hj
  simp only [pick, BitVec.getElem_ofFnLE]
  have h1 : (spread q w)[(q ⟨j, hj⟩ : Fin n)] = decide (∃ j', q j' = q ⟨j, hj⟩ ∧ w[j'] = true) := by
    simp [spread]
  rw [h1]
  have e : (∃ j', q j' = q ⟨j, hj⟩ ∧ w[j'] = true) ↔ (w[j] = true) := by
    constructor
    · rintro ⟨j', hj', hw⟩
      have : j' = ⟨j, hj⟩ := hq hj'
      rw [this] at hw
      exact hw
    · intro hw
      exact ⟨⟨j, hj⟩, rfl, hw⟩
  cases hw : w[j] with
  | true => exact decide_eq_true_iff.2 (e.2 hw)
  | false =>
    rw [decide_eq_false_iff_not]
    exact fun hex => Bool.eq_false_iff.1 hw (e.1 hex)

/-- `y` with the wires `q` overwritten by the bits of `u`. -/
private def setBitsOn {n k : ℕ} (q : Fin k → Fin n) (u : BitVec k) (y : BitVec n) : BitVec n :=
  y ^^^ spread q (pick q y ^^^ u)

private theorem pick_setBitsOn {n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q) (y : BitVec n) (u : BitVec k) :
    pick q (setBitsOn q u y) = u := by
  rw [setBitsOn, pick_xor, pick_spread q hq, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem agreeOff_setBitsOn {n k : ℕ} (q : Fin k → Fin n) (u : BitVec k) (y : BitVec n) :
    AgreeOff q y (setBitsOn q u y) := by
  intro i hi
  have hs : (spread q (pick q y ^^^ u))[(i : ℕ)] = false := by
    simp only [spread, BitVec.getElem_ofFnLE]
    rw [decide_eq_false_iff_not]
    rintro ⟨j, hj, _⟩
    exact hi j hj
  show y[(i : ℕ)] = (y ^^^ spread q (pick q y ^^^ u))[(i : ℕ)]
  rw [BitVec.getElem_xor, hs, Bool.xor_false]

private theorem eq_of_agreeOff_pick {n k : ℕ} (q : Fin k → Fin n) {x z₁ z₂ : BitVec n} (h1 : AgreeOff q x z₁)
    (h2 : AgreeOff q x z₂) (hp : pick q z₁ = pick q z₂) : z₁ = z₂ := by
  ext p hp'
  by_cases hx : ∃ j, (q j : ℕ) = p
  · obtain ⟨j, hj⟩ := hx
    have e1 : (pick q z₁)[(j : ℕ)] = z₁[(q j : ℕ)] := by simp [pick]
    have e2 : (pick q z₂)[(j : ℕ)] = z₂[(q j : ℕ)] := by simp [pick]
    rw [hp] at e1
    subst hj
    rw [← e1, ← e2]
  · have hz1 : x[p] = z₁[p] := h1 ⟨p, hp'⟩ (fun j hj => hx ⟨j, congrArg Fin.val hj⟩)
    have hz2 : x[p] = z₂[p] := h2 ⟨p, hp'⟩ (fun j hj => hx ⟨j, congrArg Fin.val hj⟩)
    rw [← hz1, ← hz2]

private theorem onQubits_star {n k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) (q : Fin k → Fin n) :
    star (onQubits U q) = onQubits (star U) q := by
  ext x y
  simp only [onQubits, Matrix.star_apply, Matrix.of_apply, apply_ite (f := star), star_zero]
  refine if_congr ?_ rfl rfl
  constructor <;> intro h i hj <;> exact (h i hj).symm

/-- A sum over the `z` that agree with `x` off `q` is a sum over `pick q z`. -/
private theorem sum_fiber_pick {n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q) (x : BitVec n) (G : BitVec k → ℂ) :
    (∑ z : BitVec n, if AgreeOff q x z then G (pick q z) else 0) = ∑ r, G r := by
  rw [← Finset.sum_fiberwise (Finset.univ) (fun z => pick q z) (fun z => if AgreeOff q x z then G (pick q z) else 0)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmem : setBitsOn q r x ∈ Finset.univ.filter (fun z => pick q z = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, pick_setBitsOn q hq x r⟩
  rw [Finset.sum_eq_single (setBitsOn q r x) (fun z hz hne => ?_) (fun hm => absurd hmem hm)]
  · rw [ite_eq_left (agreeOff_setBitsOn q r x), pick_setBitsOn q hq x r]
  · rw [Finset.mem_filter] at hz
    rw [ite_eq_right]
    intro hag
    apply hne
    refine eq_of_agreeOff_pick q hag (agreeOff_setBitsOn q r x) ?_
    rw [hz.2, pick_setBitsOn q hq x r]

/-- An injective placement preserves unitarity. -/
private theorem onQubits_unitary {n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q) {U : Matrix (BitVec k) (BitVec k) ℂ}
    (hU : star U * U = 1) : star (onQubits U q) * onQubits U q = 1 := by
  rw [onQubits_star U q]
  ext x y
  simp only [Matrix.mul_apply, Matrix.one_apply, onQubits, Matrix.of_apply]
  by_cases hxy : AgreeOff q x y
  · have trans : ∀ z, AgreeOff q x z → AgreeOff q z y := fun z h1 i hi =>
      (h1 i hi).symm.trans (hxy i hi)
    have point : ∀ z : BitVec n,
        (if AgreeOff q x z then star U (pick q x) (pick q z) else 0) *
            (if AgreeOff q z y then U (pick q z) (pick q y) else 0) =
        if AgreeOff q x z then star U (pick q x) (pick q z) * U (pick q z) (pick q y) else 0 := by
      intro z
      by_cases h1 : AgreeOff q x z
      · rw [ite_eq_left h1, ite_eq_left (trans z h1), ite_eq_left h1]
      · rw [ite_eq_right h1, zero_mul, ite_eq_right h1]
    rw [Finset.sum_congr rfl (fun z _ => point z)]
    have sf : (∑ z : BitVec n, if AgreeOff q x z then star U (pick q x) (pick q z) * U (pick q z) (pick q y) else 0)
        = ∑ r, star U (pick q x) r * U r (pick q y) :=
      sum_fiber_pick q hq x (fun r => star U (pick q x) r * U r (pick q y))
    rw [sf, ← Matrix.mul_apply, hU, Matrix.one_apply]
    by_cases h : x = y
    · rw [ite_eq_left (by rw [h]), ite_eq_left h]
    · rw [ite_eq_right (fun e => h (eq_of_agreeOff_pick q (fun i _ => rfl) hxy e)), ite_eq_right h]
  · rw [Finset.sum_eq_zero (fun z _ => by
      have h : ¬ (AgreeOff q x z ∧ AgreeOff q z y) := fun ⟨h1, h2⟩ =>
        hxy (fun i hi => (h1 i hi).trans (h2 i hi))
      by_cases h1 : AgreeOff q x z
      · by_cases h2 : AgreeOff q z y
        · exact absurd ⟨h1, h2⟩ h
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul])]
    rw [ite_eq_right]
    intro e
    subst e
    exact hxy (fun i _ => rfl)

/-- The product of the gates' operators is unitary. -/
private theorem operator_unitary {m : ℕ} (ps : List (Placed m)) :
    star (QCirc.operator ps) * QCirc.operator ps = 1 := by
  induction ps with
  | nil =>
    show star (1 : QState m) * (1 : QState m) = 1
    simp
  | cons p ps ih =>
    have hB : star p.unitary * p.unitary = 1 :=
      onQubits_unitary p.wires p.inj (gate_mat_unitary p.gate)
    show star (QCirc.operator ps * p.unitary) * (QCirc.operator ps * p.unitary) = 1
    rw [star_mul]
    calc star p.unitary * star (QCirc.operator ps) * (QCirc.operator ps * p.unitary)
        = star p.unitary * (star (QCirc.operator ps) * QCirc.operator ps) * p.unitary := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ih, Matrix.mul_one, hB]

/-- A column of a unitary has norm one. -/
private theorem sum_norm_sq_column {m : ℕ} (U : QState m) (hU : star U * U = 1) (i : BitVec m) :
    (∑ z : BitVec m, ‖U z i‖ ^ 2) = 1 := by
  have h : (∑ z : BitVec m, star U i z * U z i) = 1 := by
    have h' := congrFun (congrFun hU i) i
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_left rfl] at h'
    exact h'
  have cast' : ((∑ z : BitVec m, ‖U z i‖ ^ 2 : ℝ) : ℂ) = ∑ z : BitVec m, ((‖U z i‖ ^ 2 : ℝ) : ℂ) :=
    map_sum Complex.ofRealHom _ _
  apply Complex.ofReal_inj.1
  rw [cast', Complex.ofReal_one, ← h]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Matrix.star_apply, Complex.star_def]

/-- The final amplitudes are a column of the operator. -/
private theorem final_apply (C : QCirc) (x : List Bool) (z : BitVec C.width) :
    C.final x z = QCirc.operator C.gates z (QCirc.inputWord C.width x) := by
  simp [QCirc.final, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The probabilities of the outputs of a circuit add up to 1. -/
theorem QCirc.sum_outProb (C : QCirc) (x : List Bool) {m : ℕ} :
    ∑ y : BitVec m, C.outProb x y = 1 := by
  have hU := operator_unitary C.gates
  have key : (∑ z : BitVec C.width, ‖C.final x z‖ ^ 2) = 1 := by
    have h := sum_norm_sq_column (QCirc.operator C.gates) hU (QCirc.inputWord C.width x)
    rw [← h]
    exact Finset.sum_congr rfl fun z _ => by rw [final_apply]
  show (∑ y : BitVec m, ∑ z with z.setWidth m = y, ‖C.final x z‖ ^ 2) = 1
  rw [Finset.sum_fiberwise (Finset.univ) (fun z => z.setWidth m) (fun z => (‖C.final x z‖ ^ 2 : ℝ))]
  exact key


variable {P : Prog Empty Empty}


end Crypto.Complexity

/-! ## The meters of the machine, and what a host can do to its guest -/

namespace Crypto.Complexity

open Prog

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar}
  {P : Prog Ω Ξ} {ps : List ℕ} {T m : ℕ} {input : List Word}

/-! ### Space, depth and weight -/

/-- On every branch, halted or not, the space is at most the cost. -/
theorem _root_.Crypto.Prog.space_le_cost (P : Prog Ω Ξ) (ps : List ℕ) (T : ℕ) (input : List Word) (m : ℕ) :
    ∀ r ∈ P.run ar O R ps T input m, r.space ≤ r.cost := space_le_cost_of_run P ps T input m


/-- A gate on distinct qubits is unitary on the bank. -/
theorem gate_mem_unitaryGroup (g : Gate) {n : ℕ} {q : Fin g.numQubits → Fin n} (hq : q.Injective) :
    onQubits g.mat q ∈ Matrix.unitaryGroup (BitVec n) ℂ :=
  Matrix.mem_unitaryGroup_iff'.2 (onQubits_unitary q hq (gate_mat_unitary g))


/-! ### The bank, the branches of a run and the calls

From the definitions of `CryptoDefs` alone. Along a run the bank is exactly as wide as the qubits that the frames of
its stack hold, which the footprint counts. A branch on less fuel than a run all of whose branches have halted is the
start of one of them, and a branch on more fuel has rested: so the space that such a run keeps to bounds the bank on
every branch. And the calls of the names, each at its own cost, are paid by the steps. -/

section
open Crypto Crypto.Prog

/-! #### Rest, steps and fuel -/

/-- A position past the end holds no instruction. -/
private theorem at?_eq_none_of_size_le {Ω Ξ : Type} : ∀ (P : Prog Ω Ξ) (n : ℕ), P.size ≤ n → P.at? n = none
  | .nil, _, _ => rfl
  | .cons _ _, 0, h => by simp only [Prog.size] at h; omega
  | .cons _ P, n + 1, h => at?_eq_none_of_size_le P n (by simp only [Prog.size] at h; omega)

/-- A halted configuration rests: a step gives it back with nothing charged. -/
private theorem exec_final {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) {c : Control Ω Ξ (Transcript ar)} {K : QBank} (h : c.Final) (fuel : ℕ) :
    exec ar O R fuel ⟨c, K⟩ = [(⟨c, K⟩, { space := c.fp })] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    have hs : step ar O R (⟨c, K⟩ : Cfg Ω Ξ (Transcript ar)) = [(⟨c, K⟩, {})] := by
      simp only [step, at?_eq_none_of_size_le _ _ h.2, ret, h.1]
    simp only [exec, hs, ih, List.flatMap_singleton, List.map_singleton]
    exact congrArg (fun n => [((⟨c, K⟩ : Cfg Ω Ξ (Transcript ar)), ({ space := n } : Tally Ω Ξ))])
      (show max (max c.fp 0) c.fp = c.fp by simp)

/-- More fuel changes nothing once every branch has halted. -/
private theorem exec_add_of_final {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) : ∀ (T k : ℕ) (c : Cfg Ω Ξ (Transcript ar)),
      (∀ r ∈ exec ar O R T c, r.1.Final) → exec ar O R (T + k) c = exec ar O R T c := by
  intro T
  induction T with
  | zero =>
    intro k c h
    have hf : c.toControl.Final := h _ (List.mem_singleton_self _)
    obtain ⟨⟨a, st, l, x⟩, K⟩ := c
    exact exec_final O R hf _
  | succ T ih =>
    intro k c h
    rw [Nat.add_right_comm, exec, exec]
    refine List.flatMap_congr fun r hr => congrArg _ (ih _ r.1 fun r' hr' => ?_)
    exact h (r'.1, { space := c.fp } + r.2 + r'.2)
      (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨r', hr', rfl⟩⟩)

/-- On every branch, the space covers the footprint of the start. -/
private theorem exec_fp_le_space {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) : ∀ (fuel : ℕ) (c : Control Ω Ξ (Transcript ar)) (K : QBank),
      ∀ r ∈ exec ar O R fuel ⟨c, K⟩, c.fp ≤ r.2.space := by
  intro fuel
  cases fuel with
  | zero =>
    intro c K r hr
    rcases List.mem_singleton.1 hr with rfl
    exact le_rfl
  | succ fuel =>
    intro c K r hr
    obtain ⟨first, -, hmem⟩ := List.mem_flatMap.1 hr
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 hmem
    show c.fp ≤ max (max c.fp first.2.space) r'.2.space
    omega

/-- On every branch, the space covers the footprint of the configuration it ends in. -/
private theorem exec_end_fp_le_space {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) : ∀ (fuel : ℕ) (c : Control Ω Ξ (Transcript ar)) (K : QBank),
      ∀ r ∈ exec ar O R fuel ⟨c, K⟩, r.1.toControl.fp ≤ r.2.space := by
  intro fuel
  induction fuel with
  | zero =>
    intro c K r hr
    rcases List.mem_singleton.1 hr with rfl
    exact le_rfl
  | succ fuel ih =>
    intro c K r hr
    obtain ⟨first, hfirst, hmem⟩ := List.mem_flatMap.1 hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hmem
    have h := ih first.1.toControl first.1.bank r' hr'
    show r'.1.toControl.fp ≤ max (max c.fp first.2.space) r'.2.space
    omega

/-- Every configuration has a successor. -/
private theorem step_nonempty {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) (c : Cfg Ω Ξ (Transcript ar)) : ∃ r, r ∈ step ar O R c := by
  simp only [step]
  generalize c.a.prog.at? c.a.pc = i
  cases i with
  | none => exact ⟨_, List.mem_singleton_self _⟩
  | some instr =>
    cases instr with
    | atom u => simp only [atomEffect]; exact ⟨_, List.mem_singleton_self _⟩
    | aje _ _ _ | jmp _ | jz _ _ => exact ⟨_, List.mem_singleton_self _⟩
    | call cl _ => cases cl <;> exact ⟨_, List.mem_singleton_self _⟩
    | qgate _ _ => simp only [qgateEffect]; split <;> exact ⟨_, List.mem_singleton_self _⟩
    | measure _ r =>
      simp only [measureEffect]
      generalize qubits c.a.win c.a.w c.bank.W 1 (fun _ => c.C.aregs r) = qo
      cases qo with
      | some => exact ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨false, List.mem_cons_self .., rfl⟩, rfl⟩⟩
      | none => exact ⟨_, List.mem_singleton_self _⟩
    | qcall _ _ => exact ⟨_, List.mem_singleton_self _⟩

/-- Every configuration has a branch of any length. -/
private theorem exec_nonempty {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) : ∀ (fuel : ℕ) (c : Cfg Ω Ξ (Transcript ar)), ∃ r, r ∈ exec ar O R fuel c := by
  intro fuel
  induction fuel with
  | zero => intro c; exact ⟨_, List.mem_singleton_self _⟩
  | succ fuel ih =>
    intro c
    obtain ⟨r, hr⟩ := step_nonempty O R c
    obtain ⟨r', hr'⟩ := ih r.1
    exact ⟨_, List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨r', hr', rfl⟩⟩⟩

/-- A branch of `m` steps from `c`, then a branch of `n` steps more, is a branch of `m + n` steps from `c`, whose
space covers that of the second part. -/
private theorem exec_split {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) : ∀ (m n : ℕ) (c : Cfg Ω Ξ (Transcript ar)) (r₁ r₂ : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ),
      r₁ ∈ exec ar O R m c → r₂ ∈ exec ar O R n r₁.1 →
      ∃ r₃ ∈ exec ar O R (m + n) c, r₃.1 = r₂.1 ∧ r₂.2.space ≤ r₃.2.space := by
  intro m
  induction m with
  | zero =>
    intro n c r₁ r₂ hr₁ hr₂
    rcases List.mem_singleton.1 hr₁ with rfl
    have h : r₂ ∈ exec ar O R (0 + n) c := by rw [Nat.zero_add]; exact hr₂
    exact ⟨r₂, h, rfl, le_rfl⟩
  | succ m ih =>
    intro n c r₁ r₂ hr₁ hr₂
    obtain ⟨first, hfirst, hmem⟩ := List.mem_flatMap.1 hr₁
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hmem
    obtain ⟨r₃, hr₃, he, hs⟩ := ih n first.1 r' r₂ hr' hr₂
    refine ⟨(r₃.1, { space := c.fp } + first.2 + r₃.2), ?_, he, ?_⟩
    · rw [show m + 1 + n = m + n + 1 from by omega]
      exact List.mem_flatMap.2 ⟨first, hfirst, List.mem_map.2 ⟨r₃, hr₃, rfl⟩⟩
    · show r₂.2.space ≤ max (max c.fp first.2.space) r₃.2.space
      omega

/-! #### The bank and the stack -/

/-- The qubits that the frames of a stack hold. -/
private def stackQubits {Ω Ξ : Type} (l : List (StackFrame Ω Ξ)) : ℕ := (l.map fun p => p.qubits).sum

/-- The frames' qubits are part of the footprint. -/
private theorem stackQubits_le_fp {Ω Ξ χ : Type} (c : Control Ω Ξ χ) : stackQubits c.stack ≤ c.fp := by
  simp only [stackQubits, Control.fp]
  exact le_add_left (List.sum_le_sum fun p _ => Nat.le_add_right _ _)

/-- A coherent oracle keeps the width of the bank. -/
private theorem QBank.oracle_W {a b : ℕ} (f : BitVec a → BitVec b) (blk : ℕ → ℕ) (K : QBank) :
    (K.oracle f blk).W = K.W := by
  simp only [QBank.oracle]
  split <;> rfl

/-- A step keeps the bank as wide as the frames' qubits: a guest's are added to both, a return's leave both. -/
private theorem step_width {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) (c : Cfg Ω Ξ (Transcript ar)) {r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ}
    (hr : r ∈ step ar O R c) (h : c.bank.W = stackQubits c.stack) :
    r.1.bank.W = stackQubits r.1.stack := by
  simp only [step, stackQubits] at hr h ⊢
  generalize hi : c.a.prog.at? c.a.pc = i at hr
  cases i with
  | none =>
    simp only [ret] at hr
    cases hs : c.stack with
    | nil =>
      rw [hs] at hr
      rcases List.mem_singleton.1 hr with rfl
      exact h
    | cons p st =>
      rw [hs] at hr h
      rcases List.mem_singleton.1 hr with rfl
      simp only [Control.pop, Control.advance, List.map_cons, List.sum_cons] at h ⊢
      simp only [hs, List.tail_cons]
      omega
  | some instr =>
    cases instr with
    | atom u =>
      simp only [atomEffect] at hr
      rcases List.mem_singleton.1 hr with rfl
      exact h
    | aje _ _ _ | jmp _ | jz _ _ =>
      rcases List.mem_singleton.1 hr with rfl
      exact h
    | call cl _ =>
      cases cl with
      | name o =>
        simp only [call] at hr
        generalize c.a.names o = e at hr
        cases e with
        | oracle _ =>
          dsimp only at hr
          rcases List.mem_singleton.1 hr with rfl
          exact h
        | code _ _ _ _ =>
          dsimp only at hr
          rcases List.mem_singleton.1 hr with rfl
          simp only [Control.push, Control.write, List.map_cons, List.sum_cons]
          omega
      | text _ _ _ _ _ _ =>
        rcases List.mem_singleton.1 hr with rfl
        simp only [Control.push, QBank.extend, List.map_cons, List.sum_cons]
        omega
    | qgate _ _ =>
      simp only [qgateEffect] at hr
      split at hr
      · rcases List.mem_singleton.1 hr with rfl
        exact h
      · rcases List.mem_singleton.1 hr with rfl
        exact h
    | measure _ r =>
      simp only [measureEffect] at hr
      generalize qubits c.a.win c.a.w c.bank.W 1 (fun _ => c.C.aregs r) = qo at hr
      cases qo with
      | some =>
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
        exact h
      | none =>
        rcases List.mem_singleton.1 hr with rfl
        exact h
    | qcall o _ =>
      simp only [qcall] at hr
      generalize c.a.qnames o = e at hr
      cases e with
      | oracle _ =>
        dsimp only at hr
        split at hr
        · rcases List.mem_singleton.1 hr with rfl
          simp only [Control.advance, QBank.oracle_W]
          exact h
        · rcases List.mem_singleton.1 hr with rfl
          exact h
      | code _ _ _ _ =>
        dsimp only at hr
        split at hr
        · rcases List.mem_singleton.1 hr with rfl
          simp only [Control.push, List.map_cons, List.sum_cons]
          omega
        · rcases List.mem_singleton.1 hr with rfl
          exact h

/-- From a control whose bank holds its frames' qubits, every branch keeps the bank as wide as the frames' qubits. -/
private theorem exec_width {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) : ∀ (fuel : ℕ) (c : Control Ω Ξ (Transcript ar)) (K : QBank),
      K.W = stackQubits c.stack → ∀ r ∈ exec ar O R fuel ⟨c, K⟩, r.1.bank.W = stackQubits r.1.stack := by
  intro fuel
  induction fuel with
  | zero =>
    intro c K h r hr
    rcases List.mem_singleton.1 hr with rfl
    exact h
  | succ fuel ih =>
    intro c K h r hr
    obtain ⟨first, hfirst, hmem⟩ := List.mem_flatMap.1 hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hmem
    exact ih first.1.toControl first.1.bank
      (step_width O R (⟨c, K⟩ : Cfg Ω Ξ (Transcript ar)) hfirst h) r' hr'

/-- If every branch of `T` steps has halted with its space within `S` once `k` is added, then on every branch, on
any fuel, the footprint of the control is within the same bound: a branch on less fuel starts a branch of `T`
steps, and a branch on more fuel has rested. -/
private theorem exec_fp_le_of_halts {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) (P : Prog Ω Ξ) (ps : List ℕ) (input : List Word) (T k : ℕ) {S : ℕ∞}
    (halts : ∀ r₁ ∈ exec ar O R T (Cfg.start P ps input []),
      r₁.1.Final ∧ ((k + r₁.2.space : ℕ) : ℕ∞) ≤ S) :
    ∀ (fuel : ℕ) (r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ), r ∈ exec ar O R fuel (Cfg.start P ps input []) →
      ((k + r.1.toControl.fp : ℕ) : ℕ∞) ≤ S := by
  intro fuel r hr
  rcases Nat.lt_or_ge fuel T with hlt | hge
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    obtain ⟨r₂, hr₂⟩ := exec_nonempty O R n r.1
    obtain ⟨r₃, hr₃, -, hs⟩ := exec_split O R fuel n _ r r₂ hr hr₂
    have h₁ := exec_fp_le_space O R n r.1.toControl r.1.bank r₂ hr₂
    exact (Nat.cast_le.2 (by omega)).trans ((halts r₃ hr₃).2)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [exec_add_of_final O R T n _ fun r₁ h₁ => (halts r₁ h₁).1] at hr
    have h₁ := exec_end_fp_le_space O R T _ _ r hr
    exact (Nat.cast_le.2 (by omega)).trans ((halts r hr).2)

/-- Along a run from the start, which holds no qubit and no frame, the bank is as wide as the frames' qubits. -/
private theorem exec_width_start {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) (P : Prog Ω Ξ) (ps : List ℕ) (input : List Word) (fuel : ℕ)
    (r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ) (hr : r ∈ exec ar O R fuel (Cfg.start P ps input [])) :
    r.1.bank.W = stackQubits r.1.stack :=
  exec_width O R fuel (Cfg.start P ps input [] : Cfg Ω Ξ (Transcript ar)).toControl _ rfl r hr

/-- If every branch of `T` steps has halted, its space within `S` once the text's length is added, then on every
branch, on any fuel, the bank is within `S`. -/
private theorem exec_bank_le_of_halts {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} (O : Oracle ar)
    (R : QOracle ar) (P : Prog Ω Ξ) (ps : List ℕ) (input : List Word) (T : ℕ) {S : ℕ∞}
    (halts : ∀ r₁ ∈ exec ar O R T (Cfg.start P ps input []),
      r₁.1.Final ∧ ((P.length + r₁.2.space : ℕ) : ℕ∞) ≤ S) :
    ∀ (fuel : ℕ) (r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ), r ∈ exec ar O R fuel (Cfg.start P ps input []) →
      ((r.1.bank.W : ℕ) : ℕ∞) ≤ S := by
  intro fuel r hr
  have h₁ := exec_width_start O R P ps input fuel r hr
  have h₂ := stackQubits_le_fp r.1.toControl
  have h₃ := exec_fp_le_of_halts O R P ps input T P.length halts fuel r hr
  exact (Nat.cast_le.2 (by omega)).trans h₃

/-- What a program that keeps to `B` gives on a branch of `exec` within the time. -/
private theorem halts_of_uses {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ] {ar : Arity Ω Ξ}
    {O : Oracle ar} {R : QOracle ar} {P : Prog Ω Ξ} {ps : List ℕ} {B : Resources} {counted : Ω → Bool}
    (h : P.Uses ar ps B counted) (input : List Word)
    (r₁ : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ) (h₁ : r₁ ∈ exec ar O R B.time (Cfg.start P ps input [])) :
    r₁.1.Final ∧ ((P.length + r₁.2.space : ℕ) : ℕ∞) ≤ B.space ∧
      P.length + (ps.map wt).sum + r₁.2.own ≤ B.time ∧ P.length + r₁.2.space ≤ B.time := by
  have hh := h.halts O R input _ (List.mem_map_of_mem h₁)
  simp only [decide_eq_true_eq] at hh
  obtain ⟨⟨hfin, -⟩, hcost, hspace, -, -⟩ := hh
  refine ⟨hfin, hspace, hcost, ?_⟩
  have h₂ := exec_space_le_fp O R P ps B.time input r₁ h₁
  have h₃ := fp_start ps input
  omega

/-! #### Calls -/

/-- A name's cost: classical or coherent. -/
private def askCost {Ω Ξ : Type} (ar : Arity Ω Ξ) : Ω ⊕ Ξ → ℕ := Sum.elim (callCost ar) (callCost ar.sub)

/-- One call of `o` costs `f o`. -/
private theorem sum_mul_once {ι : Type} [DecidableEq ι] [Fintype ι] (f : ι → ℕ) (o : ι) :
    ∑ q, f q * Counts.once o q = f o := by simp [Counts.once]

/-- The calls of both kinds, at their costs. -/
private theorem sum_askCost {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] (ar : Arity Ω Ξ) (c : Counts (Ω ⊕ Ξ)) :
    ∑ q, askCost ar q * c q = ∑ o, callCost ar o * c (.inl o) + ∑ o, callCost ar.sub o * c (.inr o) := by
  rw [Fintype.sum_sum_type]
  simp only [askCost, Sum.elim_inl, Sum.elim_inr]

/-- A step's calls are paid by its steps: a call of an oracle is charged its cost. -/
private theorem step_calls_le {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ] {ar : Arity Ω Ξ}
    (O : Oracle ar) (R : QOracle ar) (c : Cfg Ω Ξ (Transcript ar)) {r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ}
    (hr : r ∈ step ar O R c) : ∑ q, askCost ar q * r.2.calls q ≤ r.2.own := by
  simp only [step] at hr
  generalize c.a.prog.at? c.a.pc = i at hr
  cases i with
  | none =>
    simp only [ret] at hr
    generalize c.stack = stk at hr
    cases stk with
    | nil => rcases List.mem_singleton.1 hr with rfl; simp
    | cons => rcases List.mem_singleton.1 hr with rfl; simp
  | some instr =>
    cases instr with
    | atom u => simp only [atomEffect] at hr; rcases List.mem_singleton.1 hr with rfl; simp
    | aje _ _ _ | jmp _ | jz _ _ => rcases List.mem_singleton.1 hr with rfl; simp
    | call cl _ =>
      cases cl with
      | name o =>
        simp only [call] at hr
        generalize c.a.names o = e at hr
        cases e with
        | oracle _ =>
          dsimp only at hr
          rcases List.mem_singleton.1 hr with rfl
          simp only [askCost, sum_mul_once, Sum.elim_inl, le_refl]
        | code _ _ _ _ =>
          dsimp only at hr
          rcases List.mem_singleton.1 hr with rfl
          simp
      | text _ _ _ _ _ _ => rcases List.mem_singleton.1 hr with rfl; simp
    | qgate _ _ =>
      simp only [qgateEffect] at hr
      split at hr <;> rcases List.mem_singleton.1 hr with rfl <;> simp
    | measure _ r =>
      simp only [measureEffect] at hr
      generalize qubits c.a.win c.a.w c.bank.W 1 (fun _ => c.C.aregs r) = qo at hr
      cases qo with
      | some =>
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
        simp
      | none => rcases List.mem_singleton.1 hr with rfl; simp
    | qcall o _ =>
      simp only [qcall] at hr
      generalize c.a.qnames o = e at hr
      cases e with
      | oracle _ =>
        dsimp only at hr
        split at hr
        · rcases List.mem_singleton.1 hr with rfl
          simp only [askCost, sum_mul_once, Sum.elim_inr, le_refl]
        · rcases List.mem_singleton.1 hr with rfl; simp
      | code _ _ _ _ =>
        dsimp only at hr
        rcases List.mem_singleton.1 hr with rfl; simp

/-- On every branch, the calls are paid by the steps. -/
private theorem exec_calls_le {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ] {ar : Arity Ω Ξ}
    (O : Oracle ar) (R : QOracle ar) : ∀ (fuel : ℕ) (c : Control Ω Ξ (Transcript ar)) (K : QBank),
      ∀ r ∈ exec ar O R fuel ⟨c, K⟩, ∑ q, askCost ar q * r.2.calls q ≤ r.2.own := by
  intro fuel
  induction fuel with
  | zero =>
    intro c K r hr
    rcases List.mem_singleton.1 hr with rfl
    simp
  | succ fuel ih =>
    intro c K r hr
    obtain ⟨first, hfirst, hmem⟩ := List.mem_flatMap.1 hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hmem
    have h₁ := step_calls_le O R (⟨c, K⟩ : Cfg Ω Ξ (Transcript ar)) hfirst
    have h₂ := ih first.1.toControl first.1.bank r' hr'
    show ∑ q, askCost ar q * (0 + first.2.calls q + r'.2.calls q) ≤ 0 + first.2.own + r'.2.own
    simp only [Nat.zero_add, mul_add, Finset.sum_add_distrib]
    omega

/-- The calls of the counted names are paid by the calls of all the names at their costs, each at least one. -/
private theorem sum_counted_calls_le {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] (ar : Arity Ω Ξ) (counted : Ω → Bool)
    (c : Counts (Ω ⊕ Ξ)) : (∑ o with counted (o.elim id ar.emb), c o : ℕ) ≤
      ∑ o, callCost ar o * c (.inl o) + ∑ o, callCost ar.sub o * c (.inr o) := by
  rw [← sum_askCost ar c]
  refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (Finset.sum_le_sum fun q _ => ?_)
  cases q with
  | inl o =>
    exact le_mul_of_one_le_left (Nat.zero_le _) (by simp only [askCost, Sum.elim_inl, callCost]; omega)
  | inr o =>
    exact le_mul_of_one_le_left (Nat.zero_le _) (by simp only [askCost, Sum.elim_inr, callCost]; omega)

end

/-! ### Calls; what a bound on time or space gives -/

variable [Fintype Ω] [Fintype Ξ] {B : Resources} {counted : Ω → Bool}

/-- The cost covers every call of an oracle, classical or coherent, at its own cost, which is at least one. -/
theorem callCost_le_cost : ∀ r ∈ P.run ar O R ps T input m, r.halted →
    ∑ o, callCost ar o * r.calls (.inl o) + ∑ o, callCost ar.sub o * r.calls (.inr o) ≤ r.cost := by
  intro r hr _
  obtain ⟨r, hmem, rfl⟩ := List.mem_map.1 hr
  simp only
  have h := exec_calls_le O R T _ _ r hmem
  have h' : ∑ q, askCost ar q * r.2.calls q ≤ P.length + (ps.map wt).sum + r.2.own := by omega
  exact (le_of_eq (sum_askCost ar r.2.calls).symm).trans h'


/-- A bound on space is a bound on qubits. -/
theorem qubitsWithin_space (h : P.Uses ar ps B counted) : P.QubitsWithin ar ps B.space :=
  fun O R input fuel r hr => exec_bank_le_of_halts O R P ps input B.time
    (fun r₁ h₁ => ⟨(halts_of_uses h input r₁ h₁).1, (halts_of_uses h input r₁ h₁).2.1⟩) fuel r hr

/-- A bound on time is a bound on qubits, on space and on queries. -/
theorem uses_time_for_all (h : P.Uses ar ps B counted) :
    P.Uses ar ps { B with qubits := B.time, space := B.time, queries := B.time } counted := by
  refine ⟨fun O R input fuel r hr => exec_bank_le_of_halts O R P ps input B.time
      (fun r₁ h₁ => ⟨(halts_of_uses h input r₁ h₁).1,
        Nat.cast_le.2 (halts_of_uses h input r₁ h₁).2.2.2⟩) fuel r hr,
    fun O R input r hr => ?_⟩
  obtain ⟨r, hmem, rfl⟩ := List.mem_map.1 hr
  simp only
  have hh := h.halts O R input _ (List.mem_map_of_mem hmem)
  have hhs := hh
  simp only [decide_eq_true_eq] at hhs
  obtain ⟨⟨-, -⟩, hcost, -, hdepth, -⟩ := hhs
  refine ⟨hh.1, hcost, Nat.cast_le.2 ?_, hdepth, Nat.cast_le.2 ?_⟩
  · have h₂ := exec_space_le_fp O R P ps B.time input r hmem
    have h₃ := fp_start ps input
    omega
  · have h₁ := sum_counted_calls_le ar counted r.2.calls
    have h₂ : (∑ o, callCost ar o * r.2.calls (.inl o) + ∑ o, callCost ar.sub o * r.2.calls (.inr o)) ≤
        ∑ q, askCost ar q * r.2.calls q := le_of_eq (sum_askCost ar r.2.calls).symm
    have h₃ := exec_calls_le O R B.time _ _ r hmem
    omega

/-! ### A host cannot interrupt its guest

Once called, a guest runs until it halts or calls one of its names. -/

variable {Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid : Ω' → ℕ × ℕ} {emb : Ξ' → Ω'}
  {fr : Callee.Frame} {a : ℕ}


/-! ### A host program at work -/


end Crypto.Complexity
