import ColumnVpHODRankActual
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
noncomputable def vp_top_degree_m {n} (S d B : Term n) : Formula 1 n :=
  .forallE (.iff (.mem .newest B.weaken) (.conj (.mem .newest d.weaken)
    (Formula.forallMem d.weaken (relLe_m S.weaken.weaken .newest (.bound 1)))))
theorem vp_top_degree_closed {n} (S d B : Term n)
    (sc : S.freeSupport=[]) (dc : d.freeSupport=[]) (bc : B.freeSupport=[]) :
    (vp_top_degree_m S d B).FreeClosed := by
  simp only [vp_top_degree_m,Definitional.Formula.FreeClosed]
  refine ⟨⟨rfl,by simpa using bc⟩,⟨rfl,by simpa using dc⟩,?_⟩
  apply (Formula.forallMem_freeClosed _ _).mpr
  exact ⟨by simpa using dc,relLe_m_freeClosed _ _ _ (by simpa using sc) rfl rfl⟩

def VpTopDegree (S d B : M.Domain) : Prop :=
  ∀y,M.mem y B↔ M.mem y d∧∀z,M.mem z d→RelLe S z y

include Z in
theorem vp_top_degree_read {n} (ρ : Env M n) (S d B : Term n) :
    Formula.satisfies ρ (vp_top_degree_m S d B)↔VpTopDegree (S.eval ρ) (d.eval ρ) (B.eval ρ) := by
  simp [vp_top_degree_m,VpTopDegree,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_forallMem_iff,relLe_sat_l Z]
  rfl

theorem vp_hod_top_degree {S w R x d q p : M.Domain}
    (_real : Baire_d I w R) (xr : M.mem x R) (deg : RelDegree R S x d)
    (dh : Hb_d q d) (po : Ob_d q p) (so : Ob_d p S) (do' : Ob_d p d) :
    ∃B : (hb_model_l Z q).Domain,VpTopDegree S d B.val∧Ob_d p B.val∧M.mem x B.val∧M.MemberSubset B.val d := by
  let φ : UnarySchema 2 := ⟨closedₛ[vp_top_degree_closed _ _ _ rfl rfl rfl] vp_top_degree_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[S,d].get i,fun _=>S⟩
  have sat B : φ.denote ρ B↔VpTopDegree S d B := by
    simp only [φ,schema_eval,vp_top_degree_read Z]; rfl
  let ψ : UnarySchema 2 := ⟨closedₛ[by apply (Formula.forallMem_freeClosed _ _).mpr; exact ⟨rfl,relLe_m_freeClosed _ _ _ rfl rfl rfl⟩]
    Formula.forallMem (.bound 2) (relLe_m (.bound 2) .newest (.bound 1))⟩
  have read y : ψ.denote ρ y↔∀z,M.mem z d→RelLe S z y := by
    simp only [ψ,schema_eval,Formula.satisfies_forallMem_iff,relLe_sat_l Z]; rfl
  obtain ⟨B,br⟩ := ZF.separation_exists_d Z ψ ρ d
  have top : VpTopDegree S d B := fun y=>(br y).trans (and_congr Iff.rfl (read y))
  have bo : Ob_d p B := by
    apply ob_closed_l Z p φ ρ (Fin.cases so (Fin.cases do' (fun i=>i.elim0)))
    intro B'
    exact (sat B').trans ⟨fun h=>Z.1.eq_of_same_members _ _ fun y=>(h y).trans (top y).symm,fun eq=>eq.symm ▸ top⟩
  have sub : M.MemberSubset B d := fun y yB=>((top y).mp yB).1
  have bh : Hb_d q B := ha_of_members_l Z (oa_bracket_l.mpr (ob_trans_l Z po bo))
    (fun y yB=>ha_trans_l dh (sub y yB))
  have xd : M.mem x d := (deg x).mpr ⟨xr,rel_le_refl Z S x⟩
  exact ⟨⟨B,bh⟩,top,bo,(top x).mpr ⟨xd,fun y yd=>((deg y).mp yd).2⟩,sub⟩
#print axioms vp_hod_top_degree
end UltimateL.RouteCol
