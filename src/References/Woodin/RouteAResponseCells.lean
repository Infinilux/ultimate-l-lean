import RouteARealMenu
import RouteAOccupiedCells
import UltimateL_WoodinGHLocalNamePresentation
import UltimateL_WoodinGHLocalSkolemFamily
import UltimateL_WoodinGHLocalSeedChart
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/- Genuine Skolem responses on an arbitrary occupied cell. The tape
presentation is built for the larger positive Jensen layer B and restricted
to C. No Skolem oracle in U, no ZF in the cell, and no choice of a real. -/
set_option maxHeartbeats 1800000 in
theorem occupied_response {w R f g β S U C B e F₀ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d S β U)
    (sU : M.mem S U) (ready : UltimateL.Intro.Remark44.Bounded.GhReadyAt S U sU)
    (rU : M.mem R U) (cU : M.mem C U) (rC : M.mem R C)
    (trC : M.TransitiveSet C) (bU : M.mem B U) (eU : M.mem e U)
    (pos : ∃ i,M.mem i e) (bLev : Ja_d S e B) (sub : M.MemberSubset C B)
    (fU : M.mem F₀ U) (ff : M.IsSetFunctionFromTo J F₀ R S) (onto : M.IsSetSurjectiveOnto J F₀ R S)
    {n} (q : UnarySchema n) (cn : Nonempty {y // M.mem y C}) :
    ∃ G, M.mem G U ∧ TypedTask Z C R G ∧ Responds (R:=R) cn q G := by
  obtain ⟨P,O,D,pU,_,oU,well,_,dU,cover,single,_⟩ :=
    gh_local_named_jensen Z real idx lim trS lev sU ready rU bU eU pos bLev fU ff onto
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨PR,prU,pr⟩ := UltimateL.Intro.RankMarker.gh_club_product Z rud pU rU
  obtain ⟨CR,crU,cr⟩ := UltimateL.Intro.RankMarker.gh_club_product Z rud cU rU
  have cv y (yc : M.mem y C) : ∃ p r, M.mem p P ∧ M.mem r R ∧ GhBoundedNameVal PR D p r y := by
    obtain ⟨p,pp,r,rr,a,pa,ay⟩ := cover y (sub y yc)
    exact ⟨p,r,pp,rr,a,(pr a).mpr ⟨p,pp,r,rr,pa⟩,pa,ay⟩
  have sv p r y z (h : GhBoundedNameVal (M:=M) PR D p r y) (h' : GhBoundedNameVal (M:=M) PR D p r z) : y=z := by
    obtain ⟨a,_,pa,ay⟩ := h
    obtain ⟨b,_,pb,bz⟩ := h'
    exact single p r y z ⟨a,pa,ay⟩ ⟨b,pb,bz⟩
  obtain ⟨G,gU,gf,resp⟩ := gh_local_skolem_for_query Z cn q lim trS lev rU cU pU prU dU oU rC trC well sv cv crU cr
  refine ⟨G,gU,?_,resp⟩
  intro K' pair
  have eq := Z.1.eq_of_same_members K' CR (fun a=>(pair a).trans (cr a).symm)
  exact eq.symm ▸ gf
#print axioms occupied_response
end UltimateL.RouteA
