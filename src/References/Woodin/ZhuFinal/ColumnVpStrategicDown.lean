import ColumnVpStrategicLaw
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Localize the actual globally constructed pair of strategy families.
The local real carrier is exactly d, not all ambient reals. -/
theorem strategic_response_down {w R S z d U V F T A : M.Domain}
    (real : Baire_d I w R) (zr : M.mem z R) (deg : RelDegree R S z d)
    (seed : Seed (M:=M) S z U)
    (fu : La_d U F) (vu : La_d U V) (au : La_d U A)
    (space : Fseq_space_d I w w T) (ff : M.IsSetFunctionFromTo I F d V)
    (fs : ∀ν,M.mem ν V→M.IsSetFunctionFromTo I ν T w)
    (cont : ∀y y' ν ν' h n m m',Rd_entry_d y ν F→Rd_entry_d y' ν' F→M.mem n w→
          M.IsSetFunctionFromTo I h n w→TrackPrefixAgree (M:=M) n y y'→Rd_entry_d h m ν→Rd_entry_d h m' ν'→m=m')
    (b : Bool)
    (win : ∀y ν,Rd_entry_d y ν F→RelLe S z y→∀x,M.mem x d→Gm_follows_d I b w ν x→
      (if b then M.mem x A else ¬M.mem x A)) :
    let W := la_model_zf_l U Z seed.transitive
    ∃(v d' T' : (relativeModel Z U).Domain),v.val=w∧d'.val=d∧T'.val=T∧
      Baire_d (kp_pair_l (ZF.modelsKP W)) v d'∧Fseq_space_d (kp_pair_l (ZF.modelsKP W)) v v T'∧
      VpStrategicResponse W ⟨S,seed.contains_left Z⟩ v d' T' ⟨A,au⟩ ⟨F,fu⟩ := by
  intro W
  let N := relativeModel Z U
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨v,d',vw,dd,real'⟩ := relative_degree_is_inner_reals Z real seed deg
  obtain ⟨T',space'⟩ := ZF.fseq_space_exists_l J W real'.1 v
  have Teq : e.map T'=T := Z.1.eq_of_same_members _ _ fun t=>
    ((finite_natural_space_image Z W e real'.1 space' t).trans (vw.symm ▸ space t).symm)
  let F' : N.Domain := ⟨F,fu⟩
  let V' : N.Domain := ⟨V,vu⟩
  let A' : N.Domain := ⟨A,au⟩
  let S' : N.Domain := ⟨S,seed.contains_left Z⟩
  let z' : N.Domain := ⟨z,seed.contains_right Z⟩
  have ff' := function_down Z W e (show M.IsSetFunctionFromTo I (e.map F') (e.map d') (e.map V') from by
    rw [show e.map d'=d from dd]
    exact ff)
  have vf ν (νV : N.mem ν V') : N.IsSetFunctionFromTo J ν T' v := function_down Z W e (show
    M.IsSetFunctionFromTo I (e.map ν) (e.map T') (e.map v) from by
      rw [Teq,show e.map v=w from vw]
      exact fs (e.map ν) (e.mem.mpr νV))
  have cont' : VpStrategicPrestrategy W v d' T' F' := by
    refine ⟨⟨V',ff',vf⟩,?_⟩
    intro y y' ν ν' h n m m' yν y'ν' nw hf ag hm hm'
    have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
    have nf := e.mem.mpr nw
    have hM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full hf
    have agM : TrackPrefixAgree (M:=M) (e.map n) (e.map y) (e.map y') := by
      intro k kn a p ka kp
      obtain ⟨k',kn',rfl⟩ := (e.full n k).mp kn
      have fy := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((real'.2 y).mp (ff'.input_mem_of_pairMember yν))
      have fy' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((real'.2 y').mp (ff'.input_mem_of_pairMember y'ν'))
      obtain ⟨a',av,rfl⟩ := (e.full v a).mp (fy.output_mem_of_pairMember ka)
      obtain ⟨p',pv,rfl⟩ := (e.full v p).mp (fy'.output_mem_of_pairMember kp)
      have eq := W.1.eq_of_same_members _ _ (ag k' kn' a' p' ((ent ..).mpr ka) ((ent ..).mpr kp))
      exact congrArg e.map eq ▸ fun _=>Iff.rfl
    rw [show e.map v=w from vw] at nf hM
    exact e.inj (cont (e.map y) (e.map y') (e.map ν) (e.map ν') (e.map h) (e.map n) (e.map m) (e.map m')
      ((ent ..).mp yν) ((ent ..).mp y'ν') nf hM agM ((ent ..).mp hm) ((ent ..).mp hm')) ▸ fun _=>Iff.rfl
  have ws : VpStrategicWinner W b S' v d' T' A' F' := by
    refine ⟨cont',?_⟩
    intro y ν yν basis
    refine ⟨vf ν (ff'.output_mem_of_pairMember yν),?_⟩
    have zd : M.mem z d := (deg z).mpr ⟨zr,rel_le_refl Z S z⟩
    have zreal : N.mem z' d' := e.mem.mp (show M.mem (e.map z') (e.map d') from by
      rw [show e.map d'=d from dd]; exact zd)
    have rel := (vp_rel_image_iff Z W e (fun a oa=>⟨⟨a,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive oa⟩,rfl⟩)).mp
      (basis z' zreal)
    intro x xd follows
    have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
    have followsM := follows_image Z W e real'.1 ((real'.2 x).mp xd) follows
    have xdM := e.mem.mpr xd
    rw [show e.map d'=d from dd] at xdM
    rw [show e.map v=w from vw] at followsM
    have yes := win (e.map y) (e.map ν) ((ent ..).mp yν) rel (e.map x) xdM followsM
    cases b with
    | true => exact e.mem.mp yes
    | false => exact fun xa=>yes (e.mem.mpr xa)
  refine ⟨v,d',T',vw,dd,Teq,real',space',?_⟩
  cases b with
  | true => exact .inl ws
  | false => exact .inr ws

#print axioms strategic_response_down
end UltimateL.RouteCol

