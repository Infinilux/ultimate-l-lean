import ColumnVpODPreserveLarge
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem baire_is_ob {w R p : M.Domain} (real : Baire_d J w R) : Ob_d p R := by
  let φ : UnarySchema 1 := ⟨closedₛ baire_m (𝒞:=kpair_convention_l) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _=>w,fun _=>w⟩
  apply ob_closed_l Z p φ ρ (fun _=>ob_ordinal_l Z p (real.1.isOrdinal K))
  intro X
  have read : φ.denote ρ X↔Baire_d J w X := by
    simp only [φ,schema_eval,baire_sat_l J Z.1]
    rfl
  exact read.trans ⟨fun h=>Z.1.eq_of_same_members X R (fun y=>(h.2 y).trans (real.2 y).symm),fun eq=>eq.symm ▸ real⟩

include Z in
theorem degree_space_is_ob {R S D p : M.Domain}
    (ro : Ob_d p R) (so : Ob_d p S) (space : RelDegreeSpace R S D) : Ob_d p D := by
  let φ : UnarySchema 2 := ⟨closedₛ relDegreeSpace_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[R,S].get i,fun _=>p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases ro (Fin.cases so (fun i=>i.elim0)))
  intro X
  have read : φ.denote ρ X↔RelDegreeSpace R S X := by
    simp only [φ,schema_eval,relDegreeSpace_sat_l Z]
    rfl
  exact read.trans ⟨fun h=>Z.1.eq_of_same_members X D (fun d=>(h d).trans (space d).symm),fun eq=>eq.symm ▸ space⟩

include Z in
theorem degree_measure_is_ob {R S D U p : M.Domain}
    (ro : Ob_d p R) (so : Ob_d p S) (do' : Ob_d p D) (law : RelMartin R S D U) : Ob_d p U := by
  let φ : UnarySchema 3 := ⟨closedₛ relMartin_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i=>[R,S,D].get i,fun _=>p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases ro (Fin.cases so (Fin.cases do' (fun i=>i.elim0))))
  intro X
  have read : φ.denote ρ X↔RelMartin R S D X := by
    simp only [φ,schema_eval,relMartin_sat_l Z]
    rfl
  exact read.trans ⟨fun h=>Z.1.eq_of_same_members X U (fun d=>(h d).trans (law d).symm),fun eq=>eq.symm ▸ law⟩

/-- Actual cone-preservation theorem, not a proxy assumption.
The extra parameter p may encode any fixed previous stack. D, U
are constructed rather than assumed OD. The statement uses the
lower-real degree object, not a selected representative. -/
theorem vp_relative_hod_preservation {w R S p a : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (so : Ob_d p S) (oa : M.IsOrdinal a)
    (counted : ∃F,M.IsSetFunctionFromTo J F w a∧M.IsSetSurjectiveOnto J F w a) :
    ∃c,M.mem c R∧∀x,M.mem x R→RelLe S c x→∀d,RelDegree R S x d→∀q,KPair_d M q p d→
      ∀y,M.MemberSubset y a→(Hb_d p y↔Hb_d q y) := by
  obtain ⟨D,space⟩ := relative_degree_space Z R S
  obtain ⟨U,law⟩ := relative_martin_exists Z R S D
  have ro := baire_is_ob Z (p:=p) real
  have do' := degree_space_is_ob Z ro so space
  have uo := degree_measure_is_ob Z ro so do' law
  obtain ⟨F,ff,fo⟩ := counted
  obtain ⟨B,bu,read⟩ := vp_od_preservation_on_large Z real.1 oa ff fo do' uo
    (relative_martin_maximal Z real ad space law) (relative_martin_complete Z real dc space law)
  obtain ⟨_,c,cr,cone⟩ := (law B).mp bu
  refine ⟨c,cr,?_⟩
  intro x xr cx d deg q pair y sub
  constructor
  · intro old
    apply ha_of_members_l Z (oa_bracket_l.mpr (ob_trans_l Z (ordered_pair_ob Z pair).1 (oa_bracket_l.mp (ha_oa_l old))))
    exact fun i iy=>ha_ordinal_l Z false q (oa.mem (sub i iy))
  · intro new
    apply ha_of_members_l Z (oa_bracket_l.mpr (read d (cone x xr d cx deg) y sub ⟨q,pair,oa_bracket_l.mp (ha_oa_l new)⟩))
    exact fun i iy=>ha_ordinal_l Z false p (oa.mem (sub i iy))

#print axioms vp_relative_hod_preservation
end UltimateL.RouteCol
