import UltimateL_WoodinGHConeGame
import YesMetaZFC.Model.SetTheory.Source.FinitePartial
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

include Z W in
/-- A full transitive inclusion shares every finite natural history,
including nonstandard internal finite lengths. It need not share reals. -/
theorem finite_natural_history_image {w : N.Domain} (hw : N.IsOmega w)
    {n s : M.Domain} (nw : M.mem n (e.map w)) (sf : Fn0_d n (e.map w) s) :
    ∃ t : N.Domain, e.map t=s := by
  obtain ⟨u,ou,us⟩ := KP.ordinal_successor_l (ZF.modelsKP W) (hw.isOrdinal (ZF.modelsKP W))
  obtain ⟨C,cl⟩ := rd_closure_exists_l (ZF.models_kpi_l W) u
  have spec := rd_closure_spec_l (ZF.models_kpi_l W) cl
  have wt : N.mem w C := spec.2.1 w us.predecessor_mem
  have tr := rd_closure_transitive_l (ZF.models_kpi_l W) ou.transitive cl
  have bigw := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hw
  have bigtr := image_transitive_l e.map e.full tr
  have pair a b (ac : M.mem a (e.map C)) (bc : M.mem b (e.map C)) :
      ∃ p,M.mem p (e.map C) ∧ Pair_d M p a b := by
    obtain ⟨a',aa,rfl⟩ := (e.full C a).mp ac
    obtain ⟨b',bb,rfl⟩ := (e.full C b).mp bc
    obtain ⟨p,pc,hp⟩ := spec.1.exists_l (ZF.modelsKP W) .pair aa bb aa
    exact ⟨e.map p,e.mem.mpr pc,image_pair_l e.map e.full hp⟩
  have union a (ac : M.mem a (e.map C)) : ∃ p,M.mem p (e.map C) ∧ M.IsUnionOf p a := by
    obtain ⟨a',aa,rfl⟩ := (e.full C a).mp ac
    obtain ⟨p,pc,hp⟩ := spec.1.exists_l (ZF.modelsKP W) .union aa aa aa
    refine ⟨e.map p,e.mem.mpr pc,?_⟩
    intro x
    constructor
    · intro xp
      obtain ⟨b,bp,rfl⟩ := (e.full p x).mp xp
      obtain ⟨d,da,bd⟩ := (hp b).mp bp
      exact ⟨e.map d,e.mem.mpr da,e.mem.mpr bd⟩
    · rintro ⟨d,da,xd⟩
      obtain ⟨d',da',rfl⟩ := (e.full a' d).mp da
      obtain ⟨b,bd,rfl⟩ := (e.full d' x).mp xd
      exact e.mem.mpr ((hp b).mpr ⟨d',da',bd⟩)
  have ins := sc_finite_function_l (ZF.modelsKP Z) bigw bigtr pair union (e.mem.mpr wt)
    (fun _ h => bigtr _ (e.mem.mpr wt) _ h) nw sf
  obtain ⟨s',_,eq⟩ := (e.full C s).mp ins
  exact ⟨s',eq⟩

theorem finite_natural_space_image {w T : N.Domain} (hw : N.IsOmega w)
    (space : Fseq_space_d I w w T) :
    Fseq_space_d J (e.map w) (e.map w) (e.map T) := by
  intro s
  constructor
  · intro st
    obtain ⟨t,tt,rfl⟩ := (e.full T s).mp st
    obtain ⟨n,nw,tf⟩ := (space t).mp tt
    exact ⟨e.map n,e.mem.mpr nw,image_function_l (hEN:=Z.1)
      (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full tf⟩
  · rintro ⟨n,nw,sf⟩
    obtain ⟨t,rfl⟩ := finite_natural_history_image Z W e hw nw (fn0_of_function_l (ZF.modelsKP Z) sf)
    obtain ⟨i,iw,rfl⟩ := (e.full w n).mp nw
    let ρ : Env N 3 := ⟨fun k => [i,w,t].get k,fun _ => t⟩
    have h := (delta0_image_l e.map e.inj e.full (fn0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ)
    have fn : Fn0_d i w t := (fn0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      (h.mpr ((fn0_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)).mpr
        (fn0_of_function_l (ZF.modelsKP Z) sf)))
    exact e.mem.mpr ((space t).mpr ⟨i,iw,fn0_function_l (ZF.modelsKP W) fn⟩)

theorem natural_parity_image {w : N.Domain} (hw : N.IsOmega w) {n : N.Domain} (nw : N.mem n w) :
    Gm_even_d I w n ↔ Gm_even_d J (e.map w) (e.map n) := by
  obtainₛ V,ev := ⟪i ∈ w | Gm_even_d(w,i)⟫ using I
  have parity := (gs_parity_iff_l W hw).mpr (fun i iw => (ev i).trans (and_iff_right iw))
  let ρ : Env N 2 := ⟨fun i => [w,V].get i,fun _ => w⟩
  have big := (gs_parity_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1)).mp
    ((delta0_image_l e.map e.inj e.full (gs_parity_delta_l (.bound 0) (.bound 1)) ρ).mp
      ((gs_parity_sat_l W.1 ρ (.bound 0) (.bound 1)).mpr parity))
  exact ((ev n).trans (and_iff_right nw)).symm.trans
    (e.mem.symm.trans ((gs_parity_iff_l Z (image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hw)).mp
      big _ (e.mem.mpr nw)))

#print axioms finite_natural_history_image
#print axioms finite_natural_space_image
#print axioms natural_parity_image
end UltimateL.HODSeat.RelativeDegree
