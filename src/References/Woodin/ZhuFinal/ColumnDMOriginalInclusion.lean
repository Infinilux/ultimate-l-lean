import UBDerivedRelativeRecovery
namespace UltimateL.RouteDM
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource
open UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal
variable {M Y D:Structure.{0}} (Z:M.Models ZF) (ZY:Y.Models ZF) (ZD:D.Models ZF)
set_option maxHeartbeats 3500000

include Z ZY in
/-- The original real generator, not merely an ordinal seed, is an
actual member of any genuine symmetric inner domain containing its
ordinal presentation and the literal symmetric reals. The resulting
principal model is exactly the original N, with both full onto and
all-ordinal maps. No determinacy of D is assumed or concluded. -/
theorem original_principal_in_symmetric (e:FullMap M Y) (r:FullMap D Y)
    {S A R U V:M.Domain} {SD RD:D.Domain}
    (eo:∀ a,Y.IsOrdinal a→∃i,e.map i=a)
    (ro:∀ a,Y.IsOrdinal a→∃i,r.map i=a)
    (seedS:Seed (M:=M) S R U) (allS:∀a,La_d U a)
    (seedA:Seed (M:=M) A R V) (allA:∀a,La_d V a)
    (asub:M.MemberSubset A R)
    (se:r.map SD=e.map S) (re:r.map RD=e.map R):
    ∃ AD VD:D.Domain,r.map AD=e.map A∧D.MemberSubset AD RD∧Seed (M:=D) AD RD VD∧
      ∃j:FullMap M (relativeModel ZD VD),Function.Surjective j.map∧
        ∀a,r.map (j.map a).val=e.map a:=by
  obtain ⟨UD,sD,_,h,onto,align⟩:=vp_relative_ground_recover Z ZD ZY e r eo ro seedS allS se re
  let N:=relativeModel ZD UD
  let inc:FullMap N D:=⟨Subtype.val,(la_inner_l ZD sD.transitive).inj,(la_inner_l ZD sD.transitive).full⟩
  let hD:FullMap M D:=⟨inc.map ∘ h.map,inc.inj.comp h.inj,by
    intro a b
    constructor
    · intro ba
      obtain ⟨b',ba',rfl⟩:=(inc.full (h.map a) b).mp ba
      obtain ⟨x,xa,rfl⟩:=(h.full a b').mp ba'
      exact ⟨x,xa,rfl⟩
    · rintro ⟨a',aa,rfl⟩
      exact inc.mem.mpr (h.mem.mpr aa)⟩
  have ordD a (oa:D.IsOrdinal a):∃ i,hD.map i=a:=by
    have aL:La_d UD a:=la_ordinal_l UD (ZF.models_kpi_l ZD) sD.transitive oa
    obtain ⟨i,eq⟩:=onto (⟨a,aL⟩:N.Domain)
    exact ⟨i,congrArg Subtype.val eq⟩
  let RD':D.Domain:=hD.map R
  have rEq:RD'=RD:=r.inj ((align R).trans re.symm)
  let AD:=hD.map A
  have sub:D.MemberSubset AD RD:=rEq ▸ (image_subset_iff_l hD.map hD.inj hD.full).mpr asub
  let idD:FullMap D D:=⟨id,fun _ _ h=>h,fun a b=>⟨fun h=>⟨b,h,rfl⟩,fun ⟨x,xa,eq⟩=>eq ▸ xa⟩⟩
  obtain ⟨VD,vD,_,j,jo,ja⟩:=vp_relative_ground_recover Z ZD ZD hD idD ordD
    (fun a _=>⟨a,rfl⟩) seedA allA (show idD.map AD=hD.map A from rfl)
    (show idD.map RD=hD.map R from rEq.symm)
  exact ⟨AD,VD,align A,sub,vD,j,jo,fun a=>congrArg r.map (ja a) |>.trans (align a)⟩

#print axioms original_principal_in_symmetric
end UltimateL.RouteDM
