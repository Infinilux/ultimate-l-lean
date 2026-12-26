import ColumnDMPrincipalADPlus
import FixedMinimalShared
namespace UltimateL.RouteDM
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource
open UltimateL.RouteOrdGame UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal
variable {M Y:Structure.{0}} (Z:M.Models ZF) (ZY:Y.Models ZF)
set_option maxHeartbeats 3500000

/-- The exact original real generator is a genuine candidate for the
new derived model in the one actual inverse Levy extension. The
witness is the old fixed successful graph, not an arbitrary local
profile or an output of an independent HC selection. -/
theorem inverse_principal_fixed_witness
    {A R V x f g E:M.Domain} {S1 R1 U1:Y.Domain} (sS:Seed (M:=Y) S1 R1 U1)
    (h:FullMap M (relativeModel ZY U1)) (onto:Function.Surjective h.map)
    (realPin:(h.map R).val=R1)
    (sA:Seed (M:=M) A R V) (allA:∀a,La_d V a)
    (ad:PrincipalADPlus Z R)
    (aSub:M.MemberSubset A R) (eSub:M.MemberSubset E R)
    (goal:GhFixedGoal (M:=M) x f g E R):
    ∃ V1,∃s:Seed (M:=Y) (h.map A).val R1 V1,
      Y.MemberSubset (h.map A).val R1∧La_d U1 (h.map A).val∧
      PrincipalADPlus (la_model_zf_l V1 ZY s.transitive) (s.real ZY)∧
      La_d V1 (h.map E).val∧Y.MemberSubset (h.map E).val R1∧
      GhFixedGoal (M:=Y) (h.map x).val (h.map f).val (h.map g).val (h.map E).val R1:=by
  let N:=relativeModel ZY U1
  let inc:FullMap N Y:=⟨Subtype.val,(la_inner_l ZY sS.transitive).inj,(la_inner_l ZY sS.transitive).full⟩
  let e:FullMap M Y:=⟨inc.map ∘ h.map,inc.inj.comp h.inj,by
    intro a b
    constructor
    · intro ba
      obtain ⟨b',ba',rfl⟩:=(inc.full (h.map a) b).mp ba
      obtain ⟨x,xa,rfl⟩:=(h.full a b').mp ba'
      exact ⟨x,xa,rfl⟩
    · rintro ⟨a',aa,rfl⟩
      exact inc.mem.mpr (h.mem.mpr aa)⟩
  have ordY a (oa:Y.IsOrdinal a):∃ i,e.map i=a:=by
    obtain ⟨i,eq⟩:=onto (⟨a,la_ordinal_l U1 (ZF.models_kpi_l ZY) sS.transitive oa⟩:N.Domain)
    exact ⟨i,congrArg Subtype.val eq⟩
  let idY:FullMap Y Y:=⟨id,fun _ _ h=>h,fun a b=>⟨fun h=>⟨b,h,rfl⟩,fun ⟨x,xa,eq⟩=>eq ▸ xa⟩⟩
  obtain ⟨V1,s,_,j,jo,align⟩:=vp_relative_ground_recover Z ZY ZY e idY ordY
    (fun a _=>⟨a,rfl⟩) sA allA (show idY.map (h.map A).val=e.map A from rfl)
    (show idY.map R1=e.map R from realPin.symm)
  have rj:j.map R=s.real ZY:=Subtype.ext ((align R).trans realPin)
  have ad':PrincipalADPlus (la_model_zf_l V1 ZY s.transitive) (s.real ZY):=
    rj ▸ dm_adplus_full_onto Z (la_model_zf_l V1 ZY s.transitive) j jo ad
  have es:La_d V1 (h.map E).val:=show La_d V1 (e.map E) from (align E) ▸ (j.map E).property
  exact ⟨V1,s,realPin ▸ (image_subset_iff_l e.map e.inj e.full).mpr aSub,(h.map A).property,
    ad',es,realPin ▸ (image_subset_iff_l e.map e.inj e.full).mpr eSub,
    realPin ▸ (fixed_truth_shared ZY Z e R x f g E).mp goal⟩

#print axioms inverse_principal_fixed_witness
end UltimateL.RouteDM
