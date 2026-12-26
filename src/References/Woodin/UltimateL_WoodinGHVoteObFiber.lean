import UltimateL_WoodinGHVoteObFlip

/-! Package a finite tuple of arbitrary reals into one real, and
choose inside its section using that real as a parameter. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable {I l h : M.Domain}

include Z in
theorem gh_ob_entry (fn : M.IsSetFunction J F) (ox : Ob_d a x) (of' : Ob_d a F)
    (val : Rd_entry_d x y F) : Ob_d a y := by
  let φ : UnarySchema 2 := ⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  let ρ : Env M 2 := ⟨fun i => [x,F].get i,fun _ => x⟩
  apply ob_closed_l Z a φ ρ (Fin.cases ox (Fin.cases of' (fun i => i.elim0)))
  intro z
  have law : φ.denote ρ z ↔ Rd_entry_d x z F := by
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  exact law.trans ⟨fun dz => fn.2 x z y dz val,fun e => e.symm ▸ val⟩

include Z in
theorem gh_name_ob {g : M.Domain → M.Domain} (name : GhRealName (M := M) w g)
    (xf : Fn0_d w w x) (ox : Ob_d a x) : Ob_d a (g x) := by
  obtain ⟨G,og,read⟩ := name.1
  let φ : UnarySchema 2 := ⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  let ρ : Env M 2 := ⟨fun i => [x,G].get i,fun _ => x⟩
  apply ob_closed_l Z a φ ρ (Fin.cases ox (Fin.cases (ob_of_od_l Z a og) (fun i => i.elim0)))
  intro z
  have law : φ.denote ρ z ↔ Rd_entry_d x z G := by
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  exact law.trans (read x xf z)

include real in
set_option maxHeartbeats 1500000 in
theorem gh_ob_fiber (op : M.IsOrdinal P) (pr : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (ot : Ob_d a T)
    (lf : M.IsSetFunctionFromTo J l w w) (ol : Od_d l) (cr : M.mem c R) (oc : Ob_d a c)
    (ne : ∃ z, Fn0_d w w z ∧ Re_d J l z c ∧ Tp_projection_d J w w Q H T z) :
    ∃ z, Fn0_d w w z ∧ Re_d J l z c ∧ Tp_projection_d J w w Q H T z ∧ Ob_d a z := by
  obtain ⟨z,zf,part,hit⟩ := ne
  obtain ⟨t,branch⟩ := gh_play_branch Z pr space zf hit
  have ow := real.1.isOrdinal K
  obtain ⟨_,I,fi,oi,idn⟩ := gh_od_identity Z real.1 (od_ordinal_l Z ow)
  have fn := fn0_function_l K fi
  have inj : M.IsSetInjectionFromTo J I w w :=
    ⟨⟨fn.1,fn.2.1,fun i iw => ⟨i,iw,(idn i i).mpr ⟨iw,rfl⟩⟩⟩,
      fun i j k ik jk => ((idn i k).mp ik).2.trans ((idn j k).mp jk).2.symm⟩
  obtain ⟨x,pick⟩ := gh_fiber_pick Z real op lf cr (I := I)
    (fun i iw => (idn i i).mpr ⟨iw,rfl⟩) fn.1.2 inj (T := T) (Q := Q) ⟨z,t,branch,part⟩
  obtain ⟨_,path,cx⟩ := pick.1
  refine ⟨x,path.1,cx,gh_play_projects_real Z real.1 pr space path,?_⟩
  let φ : UnarySchema 7 := ⟨closedₛ ghFiberPick_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 6) (.bound 7) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [w,P,Q,T,l,I,c].get i,fun _ => w⟩
  have oq := ob_product_l Z a (ob_ordinal_l Z a ow) (ob_ordinal_l Z a op) pr
  apply ob_closed_l Z a φ ρ (Fin.cases (ob_ordinal_l Z a ow) (Fin.cases (ob_ordinal_l Z a op)
    (Fin.cases oq (Fin.cases ot (Fin.cases (ob_of_od_l Z a ol)
    (Fin.cases (ob_of_od_l Z a oi) (Fin.cases oc (fun i => i.elim0))))))))
  intro y
  have law : φ.denote ρ y ↔ GhFiberPick Z w P Q T l I I c y := by
    simp only [φ,schema_eval,ghFiberPick_sat_l Z]
    rfl
  exact law.trans ⟨fun h => gh_fiber_unique Z h pick,fun e => e.symm ▸ pick⟩

#print axioms gh_ob_entry
#print axioms gh_name_ob
#print axioms gh_ob_fiber
end UltimateL.Intro.RankMarker
