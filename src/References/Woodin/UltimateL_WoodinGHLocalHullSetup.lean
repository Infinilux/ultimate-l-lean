import UltimateL_WoodinGHLocalNamePresentation
import UltimateL_WoodinGHLocalSkolemFamily

/-! The true ordinal-word presentation, formed in the original
carrier, gives all the response operators used by the finite hull.
A finite instruction is packed into one real with the original pair
indices; the natural tag is an element of the model's own omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_local_hull_instruction {w R f g z i a b : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zw : M.mem z w) (iw : M.mem i w) (ar : M.mem a R) (br : M.mem b R) :
    ∃ t h r, M.mem t R ∧ M.mem h R ∧ M.mem r R ∧
      GhCodePair w f g t h r ∧ GhCodePair w f g a b h ∧ Rd_entry_d z i t := by
  obtain ⟨t,tf,read⟩ := ZF.exists_constantFunction Z J (source := w) iw
  have rf u (ur : M.mem u R) := fn0_of_function_l K ((real.2 u).mp ur)
  have fr u (uf : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K uf)
  obtain ⟨h,p⟩ := gh_codePair_exists Z real.1 idx (rf a ar) (rf b br)
  obtain ⟨r,q⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K tf) p.1
  exact ⟨t,h,r,(real.2 t).mpr tf,fr h p.1,fr r q.1,q,p,(read z i).mpr ⟨zw,rfl⟩⟩

include Z in
set_option maxHeartbeats 2000000 in
theorem gh_local_hull_stock {w R f g z o S C X β γ FS : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (empty : ∀ x, ¬ M.mem x z) (zw : M.mem z w) (os : M.SuccessorOf o z) (ow : M.mem o w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (sX : M.mem S X) (ready : GhReadyAt (M := M) S X sX)
    (rX : M.mem R X) (cX : M.mem C X) (γX : M.mem γ X) (pos : ∃ v, M.mem v γ)
    (lev : Ja_d S γ C) (sc : M.mem S C) (fsX : M.mem FS X)
    (fs : M.IsSetFunctionFromTo J FS R S) (onto : M.IsSetSurjectiveOnto J FS R S) :
    ∃ B T Vt, M.mem B X ∧ M.mem T X ∧ M.mem Vt X ∧
      M.IsCartesianProduct J B C R ∧ (∀ G, M.mem G Vt ↔ ∃ i, Rd_entry_d i G T) ∧
      GhSkolemStock (R := R) Z ⟨⟨S,sc⟩⟩ w z o B T ghFixedHullQueries := by
  obtain ⟨P,L,Chart,pX,_,lX,well,_,chX,cover,unique,typed⟩ :=
    gh_local_named_jensen Z real idx lim trS up sX ready rX cX γX pos lev fsX fs onto
  have rud := plain_jensen_limit_rud Z lim up
  have tc := ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real rud rX
  obtain ⟨PR,prX,pr⟩ := gh_club_product Z rud pX rX
  obtain ⟨B,bX,bc⟩ := gh_club_product Z rud cX rX
  have val p r y : GhBoundedNameVal (M := M) PR Chart p r y ↔ GhLocalNameVal Chart p r y := by
    constructor
    · rintro ⟨a,_,pa,ay⟩
      exact ⟨a,pa,ay⟩
    · rintro ⟨a,pa,ay⟩
      obtain ⟨pp,rr,_⟩ := typed p r y ⟨a,pa,ay⟩
      exact ⟨a,(pr a).mpr ⟨p,pp,r,rr,pa⟩,pa,ay⟩
  obtain ⟨T,tX,stock⟩ := gh_local_skolem_stock Z ⟨⟨S,sc⟩⟩ ghFixedHullQueries real.1 empty zw os ow
    lim trS up wX rX cX pX prX chX lX sc tc well
    (fun p r y y' h h' => unique p r y y' ((val p r y).mp h) ((val p r y').mp h'))
    (fun y yc => by
      obtain ⟨p,pp,r,rr,h⟩ := cover y yc
      exact ⟨p,r,pp,rr,(val p r y).mpr h⟩) bX bc
  obtain ⟨Vt,vX,vr⟩ := rud.exists_l K .range tX tX tX
  exact ⟨B,T,Vt,bX,tX,vX,bc,vr,stock⟩

#print axioms gh_local_hull_instruction
#print axioms gh_local_hull_stock
end UltimateL.Intro.RankMarker
