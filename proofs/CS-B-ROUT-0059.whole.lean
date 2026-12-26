/-
CS-B-ROUT-0059. A witness for the distinction between the catalogue's
pointwise variational inequality and the source's user equilibrium.
Han Wu (@mimaowang), with OpenAI Codex. Statement by Boundless Research.

The example is Pigou's network with the variable link subdivided.
See Christodoulou, Mehlhorn and Pyrga, arXiv:1202.2877, Figure 1,
equation (1) and Lemma 1. The proof uses the pointwise comparison at
the equilibrium flow, even at jumps. It does not address the open
question for the deviation-limit equilibrium in equation (1).
-/
import Boundless.Problems.Curated.CoordinationMechanismsPoA
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Boundless.Problems.Curated.CoordinationMechanismsPoA

namespace PigouWitness

noncomputable section

def net : Network 3 where
  s := 0
  t := 2
  s_ne_t := by decide
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)
  a u v := if u = 0 ∧ v = 1 then 1 else 0
  b u v := if u = 0 ∧ v = 2 then 1 else 0
  a_nonneg _ _ := by split <;> norm_num
  b_nonneg _ _ := by split <;> norm_num

def splitFlow (x : ℝ) (h : 0 ≤ x) (k : x ≤ 1) : Flow net 1 where
  x u v := if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then x
    else if u = 0 ∧ v = 2 then 1 - x else 0
  nonneg _ _ := by split <;> [exact h; split <;> linarith]
  offEdge := by
    intro u v he
    fin_cases u <;> fin_cases v <;> simp [net] at he ⊢
  conservation := by
    intro v hs ht
    fin_cases v <;> simp [net] at hs ht ⊢
  value := by simp [net, Fin.sum_univ_three]

lemma cost_formula (L : Fin 3 → Fin 3 → ℝ → ℝ) (f : Flow net 1) :
    socialCost L f.x =
      f.x 0 1 * (L 0 1 (f.x 0 1) + L 1 2 (f.x 1 2)) + f.x 0 2 * L 0 2 (f.x 0 2) ∧
    f.x 0 1 + f.x 0 2 = 1 := by
  have h00 := f.offEdge 0 0 (by simp [net])
  have h10 := f.offEdge 1 0 (by simp [net])
  have h11 := f.offEdge 1 1 (by simp [net])
  have h20 := f.offEdge 2 0 (by simp [net])
  have h21 := f.offEdge 2 1 (by simp [net])
  have h22 := f.offEdge 2 2 (by simp [net])
  have hc := f.conservation 1 (by decide) (by decide)
  have hv := f.value
  simp only [show net.s = 0 from rfl, Fin.sum_univ_three, h00, h10, h11, h20, h21,
    zero_add, add_zero, sub_zero] at hc hv
  refine ⟨?_, hv⟩
  simp [socialCost, Fin.sum_univ_three, h00, h10, h11, h20, h21, h22, hc, mul_add, add_right_comm]

lemma lower_bound (M : CoordMechanism net) (f : Flow net 1)
    (h : IsEquilibrium net 1 M.modLat f) : 1 ≤ socialCost M.modLat f.x := by
  obtain ⟨hc, hv⟩ := cost_formula M.modLat f
  have hx := f.nonneg 0 1
  have hy := f.nonneg 0 2
  have hx' := M.dominates 0 1 _ hx
  have hy' := M.dominates 0 2 _ hy
  have hz' := M.dominates 1 2 _ (f.nonneg 1 2)
  simp [origLat, net] at hx' hy' hz'
  have hi := h (splitFlow 1 zero_le_one le_rfl)
  have vcmp : socialCost M.modLat f.x ≤ M.modLat 0 1 (f.x 0 1) + M.modLat 1 2 (f.x 1 2) := by
    unfold socialCost
    conv_lhs => enter [2, u, 2, v]; rw [mul_comm]
    refine hi.trans_eq ?_
    simp [splitFlow, Fin.sum_univ_three]
  rw [hc] at vcmp ⊢
  by_cases h0 : f.x 0 2 = 0
  · rw [h0, add_zero] at hv
    rw [hv, h0, one_mul, zero_mul, add_zero]
    rw [hv] at hx'
    linarith
  · have hpos := lt_of_le_of_ne hy (Ne.symm h0)
    have hfast : 1 ≤ M.modLat 0 1 (f.x 0 1) + M.modLat 1 2 (f.x 1 2) := by
      by_contra! hlt
      nlinarith [mul_pos hpos (sub_pos.mpr (hlt.trans_le hy')),
        congrArg (fun z => z * (M.modLat 0 1 (f.x 0 1) + M.modLat 1 2 (f.x 1 2))) hv]
    nlinarith [mul_le_mul_of_nonneg_left hfast hx, mul_le_mul_of_nonneg_left hy' hy]

lemma half_cost : socialCost (origLat net)
    (splitFlow (1/2) (by norm_num) (by norm_num)).x = 3/4 := by
  norm_num [socialCost, Fin.sum_univ_three, origLat, splitFlow, net]

end

end PigouWitness

open PigouWitness

theorem BR.solution : ¬ Boundless.Problems.Curated.CoordinationMechanismsPoA.Goal := by
  rintro ⟨α, ha, hall⟩
  obtain ⟨M, hM⟩ := hall 3 net
  obtain ⟨hex, hcost⟩ := hM 1 zero_lt_one
  obtain ⟨f, hf⟩ := hex ⟨splitFlow 1 zero_le_one le_rfl⟩
  have h := hcost f hf (splitFlow (1/2) (by norm_num) (by norm_num))
  rw [half_cost] at h
  linarith [lower_bound M f hf]
