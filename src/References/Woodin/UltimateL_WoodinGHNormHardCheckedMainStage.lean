import UltimateL_WoodinGHNormRawMainMinimum
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead ghNormRawExists ghNormRawMainMinimum

/-- This matrix witnesses checked raw legality plus checked global
minimum-main. Its seven leading arithmetic names are locally bound;
their source in the existence theorem is the real native arithmetic
chart. This is not by itself a universal validity test for arbitrary
arithmetic helper packets. -/
noncomputable def ghNormRawMainStage (eval : Rt_form_m 4) : Rt_form_m 3 :=
  let a := ghNormOldIx (k:=3) 7
  let u := ghNormNameIx (k:=3) 7
  ghNormExistsBlock 7 (.conj (ghNormRawExists eval a (a 1) (a 2) u)
    (ghNormRawMainMinimum eval a (a 1) (a 2) u))

/-- Starting with the actual hard branch provides a *single* globally
selected H, a constructed arithmetic chart independent of H, and a real
formula with exactly x,f,g as its free variables that accepts their
actual packet at the raw and minimum-main stages. -/
theorem gh_norm_hard_checked_main_stage {w R I x f g E A S U β ζ θ B Y : M.Domain}
    (real : Baire_d J w R) (words : Fseq_space_d J w w I) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (ad : AD_d J) (xr : M.mem x R)
    (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) (mn : GhDegreeMinimum Z R I)
    (br : M.MemberSubset B R) (source : Seed (M:=M) B R Y) (gen : ∀ y, La_d Y y) :
    let eval := ghNormExternalEval ghNormActualWindowRead
    ∃ b C aux F H, b.w=w ∧ b.T=I ∧ GhNormArithmeticDiagram Z b w R f g C aux F ∧
      GhNormSelected Z (b:=b) R x f g H ∧ GhNormCertPassingRow Z w R I x f g eval H ∧
      Rt_truth_d (ghNormPackedLanes Z w R f g aux H) R (ghNormRawMainStage eval) (fun i=>[x,f,g].get i) := by
  dsimp only
  obtain ⟨b,C,aux,F,arith⟩ := gh_norm_arithmetic_diagram_exists Z real idx
  have ew := arith.omega
  subst w
  have et : b.T=I := Z.1.eq_of_same_members _ _ (fun s=>(arith.basis.finite s).trans (words s).symm)
  subst I
  obtain ⟨H,selected,pass⟩ := gh_norm_hard_selected_passing Z arith.basis idx xr th zero hard mn br source gen
  refine ⟨b,C,aux,F,H,rfl,rfl,arith,selected,pass,?_⟩
  obtain ⟨B',P',S',γ,D',t',frame⟩ := selected
  obtain ⟨n,ns⟩ := arith.fields
  let eval := ghNormExternalEval ghNormActualWindowRead
  let v : Fin 3→M.Domain := fun i=>[x,f,g].get i
  let s := ghNormBlockVals 7 n v
  let a := ghNormOldIx (k:=3) 7
  let u := ghNormNameIx (k:=3) 7
  have vr : ∀i,M.mem (v i) R := Fin.cases xr (Fin.cases
    ((real.2 f).mpr (fn0_function_l K idx.fst)) (Fin.cases ((real.2 g).mpr (fn0_function_l K idx.snd)) (fun i=>i.elim0)))
  have back i : s (a i) = v i := gh_norm_block_old n v i
  have front i : s (u i)=n i := gh_norm_block_name n v i
  have sr := gh_norm_block_real n v (fun i=>(ns i).1) vr
  have vf : s (a 1)=f := back _
  have vg : s (a 2)=g := back _
  have vx : s (a 0)=x := back _
  have slots : s ∘ a = fun i=>[s (a 0),f,g].get i := by
    rw [vx];exact funext back
  have names i : Rd_entry_d (s (u i)) (ghNormArithmeticValues b R i) F := (front i).symm ▸ (ns i).2
  have raw := gh_norm_raw_exists_exact Z arith.basis dc idx ad frame.genuine.mainSubset arith eval a
    (a 1) (a 2) u s vf vg sr slots names
  have min' := gh_norm_raw_main_minimum_exact Z arith.basis dc idx ad frame.genuine.mainSubset arith eval a
    (a 1) (a 2) u s vf vg sr slots names
  rw [vx] at raw min'
  apply (gh_norm_exists_block_exact ..).mpr
  exact ⟨n,fun i=>(ns i).1,raw.mpr ⟨B',γ,t',frame.legal_core⟩,min'.mpr frame.minimum_main⟩

#print axioms gh_norm_hard_checked_main_stage
end UltimateL.Intro.RankMarker