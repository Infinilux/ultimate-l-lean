import UltimateL_WoodinGHSlidingCatalog
import UltimateL_WoodinGHLocalHullSetup
import UltimateL_WoodinGHNestedReady
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

/- Local construction for an arbitrary finite query list. The
instruction and iteration are those of the single-level hull. Here
we retain the coded Skolem closure, for use inside one DC relation. -/
include Z in
set_option maxHeartbeats 2000000 in
theorem gh_sliding_stock (Φ : Lr_family) {w R f g z o S C X β γ FS : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (empty : ∀ x, ¬ M.mem x z) (zw : M.mem z w) (os : M.SuccessorOf o z) (ow : M.mem o w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (sX : M.mem S X) (ready : GhReadyAt (M := M) S X sX)
    (rX : M.mem R X) (cX : M.mem C X) (γX : M.mem γ X) (pos : ∃ v, M.mem v γ)
    (lev : Ja_d S γ C) (sc : M.mem S C) (fsX : M.mem FS X)
    (fs : M.IsSetFunctionFromTo J FS R S) (onto : M.IsSetSurjectiveOnto J FS R S) :
    ∃ B T Vt, M.mem B X ∧ M.mem T X ∧ M.mem Vt X ∧
      M.IsCartesianProduct J B C R ∧ (∀ G, M.mem G Vt ↔ ∃ i, Rd_entry_d i G T) ∧
      GhSkolemStock (R := R) Z ⟨⟨S,sc⟩⟩ w z o B T Φ := by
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
  obtain ⟨T,tX,stock⟩ := gh_local_skolem_stock Z ⟨⟨S,sc⟩⟩ Φ real.1 empty zw os ow
    lim trS up wX rX cX pX prX chX lX sc tc well
    (fun p r y y' h h' => unique p r y y' ((val p r y).mp h) ((val p r y').mp h'))
    (fun y yc => by
      obtain ⟨p,pp,r,rr,h⟩ := cover y yc
      exact ⟨p,r,pp,rr,(val p r y).mpr h⟩) bX bc
  obtain ⟨Vt,vX,vr⟩ := rud.exists_l K .range tX tX tX
  exact ⟨B,T,Vt,bX,tX,vX,bc,vr,stock⟩


private set_predicate GhMovingStage / ghMovingStage_m (R Q i y) in M :=
  ⟪∃ G, ∃ r ∈ R, rd_entry0_sat_l(i,G,Q) ∧ rd_entry0_sat_l(r,y,G)⟫

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_sliding_closed_of_run {w z R C S Q V H T o B : M.Domain}
    (hw : M.IsOmega w) (sc : M.mem S C) (sub : M.MemberSubset H C)
    (cu : M.mem C U) (tc : M.TransitiveSet C)
    (qf : M.IsSetFunctionFromTo J Q w V)
    (hit : ∀ y, M.mem y H ↔ ∃ i, M.mem i w ∧ ∃ G, Rd_entry_d i G Q ∧
      ∃ r, M.mem r R ∧ Rd_entry_d r y G)
    {Φ : Lr_family} (cat : GhSlideCatalog U D Φ) (stock : GhSkolemStock (R := R) Z ⟨⟨S,sc⟩⟩ w z o B T Φ)
    (keep : ∀ i j G G', M.SuccessorOf j i → Rd_entry_d i G Q → Rd_entry_d j G' Q →
      ∀ r y, M.mem r R → Rd_entry_d r y G → ∃ r', M.mem r' R ∧ Rd_entry_d r' y G')
    (pair : ∀ i j G G', M.SuccessorOf j i → Rd_entry_d i G Q → Rd_entry_d j G' Q →
      ∀ r s a b p, M.mem r R → M.mem s R → Rd_entry_d r a G → Rd_entry_d s b G →
        KPair_d M p a b → ∃ t, M.mem t R ∧ Rd_entry_d t p G')
    (app : ∀ i j G G', M.SuccessorOf j i → Rd_entry_d i G Q → Rd_entry_d j G' Q →
      ∀ k L r s t a y, Rd_entry_d k L T → M.mem r R → M.mem s R → Rd_entry_d r t G →
        KPair_d M a t s → Rd_entry_d a y L → ∃ u, M.mem u R ∧ Rd_entry_d u y G') :
    GhSlideClosed D C H := by
  have adj {i j y} (jw : M.mem j w) (succ : M.SuccessorOf j i) (h : GhMovingStage R Q i y) :
      GhMovingStage R Q j y := by
    obtain ⟨G,r,rr,ig,ry⟩ := h
    obtain ⟨G',_,jg⟩ := qf.2.2 j jw
    obtain ⟨s,sr,sy⟩ := keep i j G G' succ ig jg r y rr ry
    exact ⟨G',s,sr,jg,sy⟩
  have persist : ∀ j, M.mem j w → ∀ i, M.mem i j →
      ∀ y, GhMovingStage R Q i y → GhMovingStage R Q j y := by
    apply hw.induction (fun j => ∀ i, M.mem i j → ∀ y, GhMovingStage R Q i y → GhMovingStage R Q j y)
    · obtainₛ D,read := ⟪j ∈ w | ∀ i ∈ j, ∀ y, GhMovingStage(R,Q,i,y) → GhMovingStage(R,Q,j,y)⟫
      exact ⟨D,read⟩
    · intro a empty i hi
      exact (empty i hi).elim
    · intro j jw ih k succ i ki y iy
      obtain ⟨k',s',kw'⟩ := hw.1.2 j jw
      have kw : M.mem k w :=
        (Z.1.eq_of_same_members k' k (fun t => (s' t).trans (succ t).symm)) ▸ kw'
      rcases (succ i).mp ki with lt|eq
      · exact adj kw succ (ih i lt y iy)
      · exact adj kw succ ((Z.1.eq_of_same_members i j eq) ▸ iy)
  have both {i j a b} (iw : M.mem i w) (jw : M.mem j w)
      (ia : GhMovingStage R Q i a) (jb : GhMovingStage R Q j b) :
      ∃ k, M.mem k w ∧ GhMovingStage R Q k a ∧ GhMovingStage R Q k b := by
    let ord := hw.isOrdinal K
    rcases KP.ordinal_trichotomy_l K (ord.mem iw) (ord.mem jw) with rfl|lt|gt
    · exact ⟨i,iw,ia,jb⟩
    · exact ⟨j,jw,persist j jw i lt a ia,jb⟩
    · exact ⟨i,iw,ia,persist i iw j gt b jb⟩
  have pairH p a b (ah : M.mem a H) (bh : M.mem b H) (pp : KPair_d M p a b) : M.mem p H := by
    obtain ⟨i,iw,G,ig,r,rr,ra⟩ := (hit a).mp ah
    obtain ⟨j,jw,L,jl,s,sr,sb⟩ := (hit b).mp bh
    obtain ⟨k,kw,⟨P,x,xr,kp,xa⟩,⟨P',y,yr,kp',yb⟩⟩ :=
      both iw jw ⟨G,r,rr,ig,ra⟩ ⟨L,s,sr,jl,sb⟩
    have eq := qf.1.2 k P P' kp kp'
    subst P'
    obtain ⟨l,next,lw⟩ := hw.1.2 k kw
    obtain ⟨D,_,ld⟩ := qf.2.2 l lw
    obtain ⟨u,ur,up⟩ := pair k l P D next kp ld x y a b p xr yr xa yb pp
    exact (hit p).mpr ⟨l,lw,D,ld,u,ur,up⟩
  constructor
  · intro a ah b bh
    obtain ⟨p,ab⟩ := J.total a b
    exact ⟨p,pairH p a b ah bh ab,ab⟩
  intro W wd t th y yc good
  obtain ⟨q,member,col⟩ := cat.2 W wd
  let cn : Nonempty {x // M.mem x C} := ⟨⟨S,sc⟩⟩
  obtain ⟨v,tp,h⟩ := (col C cu tc cn t (sub t th) ⟨y,yc⟩).mp good
  obtain ⟨k,L,kl,resp⟩ := stock.2.2 q member
  obtain ⟨r,a,z',rr,pa,ay,truth⟩ := resp (rt_env_l cn Fin.castSucc v) v t (sub t th)
    (fun _ => rfl) tp ⟨⟨y,yc⟩,h⟩
  obtain ⟨i,iw,G,ig,s,sr,st⟩ := (hit t).mp th
  obtain ⟨j,next,jw⟩ := hw.1.2 i iw
  obtain ⟨G',_,jg⟩ := qf.2.2 j jw
  obtain ⟨u,ur,uy⟩ := app i j G G' next ig jg k L s r t a z'.val kl sr rr st pa ay
  have yh := (hit z'.val).mpr ⟨j,jw,G',jg,u,ur,uy⟩
  exact ⟨z'.val,yh,(col C cu tc cn t (sub t th) z').mpr ⟨v,tp,truth⟩⟩

#print axioms gh_sliding_stock
#print axioms gh_sliding_closed_of_run
end UltimateL.Intro.RankMarker
