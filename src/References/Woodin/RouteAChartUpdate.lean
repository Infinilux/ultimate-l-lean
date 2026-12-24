import RouteAChartNative
import RouteAMovingStock
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
def Named (R F y : M.Domain) : Prop := ∃ r, M.mem r R ∧ Rd_entry_d r y F

/-- An actual next real-chart in the original U. The smaller-cell function
G, one new constant d, and the envelope D may change at each stage. Gives
retention, pair closure, recovery of actual G-values, and the new name. -/
theorem moving_chart_update {β S U w R f g z o k l C D G F d : M.Domain}
    (lim : M.IsLimitOrdinal β) (ts : M.TransitiveSet S) (up : Ja_d S β U)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zu : M.mem z U) (ou : M.mem o U) (ku : M.mem k U)
    (lw : M.mem l w) (kw : M.mem k w) (ow : M.mem o w) (zw : M.mem z w)
    (zo : z≠o) (kz : k≠z) (ko : k≠o) (lz : l≠z) (lo : l≠o) (lk : l≠k)
    (wu : M.mem w U) (ru : M.mem R U) (fu : M.mem f U) (gu : M.mem g U)
    (cu : M.mem C U) (du : M.mem D U) (Gu : M.mem G U) (Fu : M.mem F U)
    (dU : M.mem d U) (dD : M.mem d D) (rd : Rd_closed_d D) (cd : M.MemberSubset C D)
    (response : ∀ A, M.IsCartesianProduct J A C R → M.IsSetFunctionFromTo J G A C)
    (ff : M.IsSetFunctionFromTo J F R D) (r0 : M.Domain) (r0R : M.mem r0 R) :
    ∃ F', M.mem F' U ∧ M.IsSetFunctionFromTo J F' R D ∧
      (∀ y, Named (M := M) R F y → Named R F' y) ∧
      (∀ x y p, Named R F x → Named R F y → KPair_d M p x y → Named R F' p) ∧
      (∀ x r a y, Named R F x → M.mem r R → KPair_d M a x r → Rd_entry_d a y G → Named R F' y) ∧
      Named R F' d := by
  let rud := plain_jensen_limit_rud Z lim up
  obtain ⟨A,au,ac⟩ := gh_club_product Z rud cu ru
  obtain ⟨B,bu,bd⟩ := gh_club_product Z rud du ru
  have ab : M.MemberSubset A B := by
    intro a aA
    obtain ⟨x,xc,r,rr,pa⟩ := (ac a).mp aA
    exact (bd a).mpr ⟨x,cd x xc,r,rr,pa⟩
  obtain ⟨G',g'u,g'f,extend⟩ := extend_moving_graph K rud au bu Gu dU dD ab cd (response A ac)
  obtain ⟨T,V,tu,vu,tf,tr,vr⟩ := singleton_dispatch K rud ku g'u
  have pairD x (xd : M.mem x D) y (yd : M.mem y D) : ∃ p,M.mem p D ∧ KPair_d M p x y := by
    obtain ⟨p,pa⟩ := J.total x y
    exact ⟨p,rd .opair x y x xd yd xd p (rd_opair_value_l K.1 pa),pa⟩
  let v := gh_hull_step_params (M := M) w R D f g z o d T V B
  have vu' (i : Fin 11) : M.mem (v i) U := by
    have h : v i ∈ [w,R,D,f,g,z,o,d,T,V,B] := List.get_mem .. 
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> assumption
  let env : Nat → M.Domain := fun _ => d
  obtain ⟨F',ff',yes,_,local'⟩ := gh_local_hull_step Z env real idx zw zo dD pairD tf
    (fun i L e => ((tr i L).mp e).2 ▸ g'f) vr bd lim ts up vu' F ff
  obtain ⟨_,rows⟩ := (gh_hull_step_denote Z w R D f g z o d T V B F F' env).mp yes
  have emit i (iw : M.mem i w) b c (br : M.mem b R) (cr : M.mem c R) y (yd : M.mem y D)
      (res : GhHullResult D z o d T V B F i b c y) : Named R F' y := by
    obtain ⟨t,h,r,rt,rh,rr,p1,p2,tag⟩ := gh_local_hull_instruction Z real idx zw iw br cr
    exact ⟨r,rr,(rows r rr y yd).mpr ((gh_hull_act_iff Z ..).mpr
      ⟨t,rt,h,rh,b,br,c,cr,i,iw,p1,p2,tag,res⟩)⟩
  refine ⟨F',local' Fu,ff',?_,?_,?_,?_⟩
  · rintro y ⟨b,br,by'⟩
    exact emit z zw b r0 br r0R y (ff.output_mem_of_pairMember by') (.inl ⟨rfl,by'⟩)
  · rintro x y p ⟨b,br,bx⟩ ⟨c,cr,cy⟩ pp
    have xd := ff.output_mem_of_pairMember bx
    have yd := ff.output_mem_of_pairMember cy
    exact emit o ow b c br cr p (rd .opair x y x xd yd xd p (rd_opair_value_l K.1 pp))
      (.inr (.inl ⟨rfl,x,xd,y,yd,bx,cy,pp⟩))
  · rintro x r a y ⟨b,br,bx⟩ rr pa ay
    have ax := g'f.input_mem_of_pairMember ((extend a y).mpr (.inl ay))
    have yg := g'f.output_mem_of_pairMember ((extend a y).mpr (.inl ay))
    have tog := (tr k G').mpr ⟨rfl,rfl⟩
    exact emit k kw b r br rr y yg (.inr (.inr ⟨⟨kz,ko⟩,.inl
      ⟨G',(vr G').mpr ⟨k,tog⟩,a,ax,x,ff.output_mem_of_pairMember bx,tog,bx,pa,
        (extend a y).mpr (.inl ay)⟩⟩))
  · exact emit l lw r0 r0 r0R r0R d dD (.inr (.inr ⟨⟨lz,lo⟩,.inr
      ⟨fun L _ yes => lk ((tr l L).mp yes).1,rfl⟩⟩))

#print axioms moving_chart_update
end UltimateL.RouteA
