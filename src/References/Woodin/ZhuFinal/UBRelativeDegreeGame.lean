import UBRelativeDegreeBase
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "entry" => image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1

theorem full_turn_image {w n : N.Domain} (hw : N.IsOmega w) (nw : N.mem n w) (b : Bool) :
    Gm_turn_d I b w n ↔ Gm_turn_d J b (e.map w) (e.map n) := by
  cases b with
  | true => exact natural_parity_image Z W e hw nw
  | false => exact not_congr (natural_parity_image Z W e hw nw)

/-- The identical natural strategy, decoded by the actual real in any
full inner model. No same-real hypothesis. -/
theorem strategy_from_real {w T E σ : M.Domain} {v c : N.Domain}
    (hw : N.IsOmega v) (eq : e.map v=w)
    (space : Fseq_space_d J w w T) (num : Gs_number_d J w T E)
    (cr : N.IsSetFunctionFromTo I c v v)
    (decode : Gs_decode_d J w T E (e.map c) σ) :
    ∃ s : N.Domain, e.map s=σ := by
  subst w
  obtain ⟨S,sf⟩ := ZF.fseq_space_exists_l I W hw v
  obtain ⟨F,idx⟩ := gs_number_exists_l I W hw sf
  have tEq : e.map S=T := Z.1.eq_of_same_members _ _ fun a =>
    (finite_natural_space_image Z W e hw sf a).trans (space a).symm
  subst T
  have iEq : e.map F=E := (idx.image_l W Z e.map e.inj e.full hw).unique_l J Z.1 num
  subst E
  obtain ⟨s,sd⟩ := gs_decode_l I W idx.function.1 cr
  refine ⟨s,?_⟩
  have fs := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full sd.1
  apply fs.1.1.eq_of_pairMember_iff Z.1 decode.1.1.1
  intro a b
  constructor
  · intro ab
    obtain ⟨u,us,rfl⟩ := (e.full S a).mp (fs.input_mem_of_pairMember ab)
    obtain ⟨t,_,rfl⟩ := (e.full v b).mp (fs.output_mem_of_pairMember ab)
    obtain ⟨i,ui,it⟩ := (sd.2 u t us).mpr ((entry u t s).mpr ab)
    exact (decode.2 _ _ (e.mem.mpr us)).mp ⟨e.map i,(entry u i F).mp ui,(entry i t c).mp it⟩
  · intro ab
    obtain ⟨u,us,rfl⟩ := (e.full S a).mp (decode.1.input_mem_of_pairMember ab)
    obtain ⟨t,_,rfl⟩ := (e.full v b).mp (decode.1.output_mem_of_pairMember ab)
    obtain ⟨i,ui,it⟩ := (decode.2 _ _ (e.mem.mpr us)).mpr ab
    obtain ⟨j,_,rfl⟩ := (e.full v i).mp (num.function.1.output_mem_of_pairMember ui)
    exact (entry u t s).mp ((sd.2 u t us).mp ⟨j,(entry u j F).mpr ui,(entry j t c).mpr it⟩)

theorem turns_image {w L H : N.Domain} (t : Turns W w L H) :
    Turns Z (e.map w) (e.map L) (e.map H) := by
  have l := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full t.left
  have r := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full t.right
  refine ⟨image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) t.hw,l,r,?_,?_,?_,?_,?_⟩
  · intro i n edge
    obtain ⟨u,_,rfl⟩ := (e.full w i).mp (l.1.input_mem_of_pairMember edge)
    obtain ⟨v,vw,rfl⟩ := (e.full w n).mp (l.1.output_mem_of_pairMember edge)
    exact (natural_parity_image Z W e t.hw vw).mp (t.even u v ((entry u v L).mpr edge))
  · intro i n edge
    obtain ⟨u,_,rfl⟩ := (e.full w i).mp (r.1.input_mem_of_pairMember edge)
    obtain ⟨v,vw,rfl⟩ := (e.full w n).mp (r.1.output_mem_of_pairMember edge)
    exact (not_congr (natural_parity_image Z W e t.hw vw)).mp (t.odd u v ((entry u v H).mpr edge))
  · intro i n edge
    obtain ⟨u,_,rfl⟩ := (e.full w i).mp (l.1.input_mem_of_pairMember edge)
    obtain ⟨v,_,rfl⟩ := (e.full w n).mp (l.1.output_mem_of_pairMember edge)
    exact (t.lowL u v ((entry u v L).mpr edge)).imp (congrArg e.map) e.mem.mpr
  · intro i n edge
    obtain ⟨u,_,rfl⟩ := (e.full w i).mp (r.1.input_mem_of_pairMember edge)
    obtain ⟨v,_,rfl⟩ := (e.full w n).mp (r.1.output_mem_of_pairMember edge)
    exact e.mem.mpr (t.lowH u v ((entry u v H).mpr edge))
  · intro n nw
    obtain ⟨v,vw,rfl⟩ := (e.full w n).mp nw
    obtain ⟨u,uw,ed⟩ := t.cover v vw
    exact ⟨e.map u,e.mem.mpr uw,ed.imp ((entry u v L).mp) ((entry u v H).mp)⟩

theorem re_image {w L r x : N.Domain} (lf : N.IsSetFunctionFromTo I L w w)
    (rf : N.IsSetFunctionFromTo I r w w) (rel : Re_d I L r x) :
    Re_d J (e.map L) (e.map r) (e.map x) := by
  have Lf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full lf
  have Rf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full rf
  refine ⟨?_,?_⟩
  · intro p px
    obtain ⟨q,qx,rfl⟩ := (e.full x p).mp px
    obtain ⟨a,b,ab⟩ := rel.1 q qx
    exact ⟨e.map a,e.map b,image_kpair_l e.map e.full ab⟩
  · intro i a
    constructor
    · intro ia
      obtain ⟨u,v,uv,rfl,rfl⟩ := (image_entries_l e.map e.full rel.1 i a).mp ia
      obtain ⟨n,un,nv⟩ := (rel.2 u v).mp uv
      exact ⟨e.map n,(entry u n L).mp un,(entry n v r).mp nv⟩
    · rintro ⟨n,in',na⟩
      obtain ⟨u,_,rfl⟩ := (e.full w i).mp (Lf.input_mem_of_pairMember in')
      obtain ⟨j,_,rfl⟩ := (e.full w n).mp (Lf.output_mem_of_pairMember in')
      obtain ⟨b,_,rfl⟩ := (e.full w a).mp (Rf.output_mem_of_pairMember na)
      exact (entry u b x).mp ((rel.2 u b).mpr ⟨j,(entry u j L).mpr in',(entry j b r).mpr na⟩)

theorem follows_image {w r σ : N.Domain} (hw : N.IsOmega w) (rf : N.IsSetFunctionFromTo I r w w)
    {b : Bool} (follow : Gm_follows_d I b w σ r) :
    Gm_follows_d J b (e.map w) (e.map σ) (e.map r) := by
  have wM := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hw
  have rM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full rf
  intro n nw turn s rest a na
  obtain ⟨i,iw,rfl⟩ := (e.full w n).mp nw
  obtain ⟨v,vw,rfl⟩ := (e.full w a).mp (rM.output_mem_of_pairMember na)
  obtain ⟨t,tf,cut,_⟩ := ds_prefix_l I W hw rf iw
  have cM := image_restriction_l W Z e.map e.inj e.full rf.1.1 cut
  obtain rfl := rest.eq Z.1 cM
  exact (entry t v σ).mp (follow i iw ((full_turn_image Z W e hw iw b).mpr turn) t cut v ((entry i v r).mpr na))

#print axioms re_image
#print axioms follows_image
#print axioms full_turn_image
#print axioms strategy_from_real
#print axioms turns_image
end UltimateL.HODSeat.RelativeDegree
