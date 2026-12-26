import UltimateL_WoodinGHUBMeetingSlots

/-! A state consists of an internal word of parameters and a nonempty
open set. At every move we either append the required closure value
or append a specific condition witnessing the scheduled dense set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {w d o f P i Y W s X T R A L r F E S U : M.Domain}
  (hw : M.IsOmega w) (zero : ∀ x, ¬ M.mem x o) (ow : M.mem o w)
  (cal : GhUBCalendar (M:=M) w d) (words : Fseq_space_d I w Y W)
  (ff : M.IsSetFunctionFromTo I f W Y) (pos : OpenPoset (M:=M) X T P U)
  (py : M.MemberSubset P Y)

include hw zero cal words ff py in
theorem gh_ub_response {p : M.Domain} (hp : M.mem p P) (sf : Fn0_d i Y s) :
    ∃ z q, M.mem z Y ∧ M.mem q P ∧ M.MemberSubset q p ∧ GhUBResponse (M:=M) w d o f P i s z q := by
  by_cases has : ∃ D, GhUBMeetTask (M:=M) w d o P i s D
  · obtain ⟨D,a,aw,k,_,su,task,aD,dense⟩ := has
    obtain ⟨q,hq,qD,sub⟩ := dense p hp
    refine ⟨q,q,py q hq,hq,sub,?_,?_⟩
    · rintro y ⟨v,u,used,_,_⟩
      exact (zero a ((cal.unique task used).2 ▸ su.predecessor_mem)).elim
    rintro B ⟨b,_,l,_,sb,other,bB,_⟩
    obtain rfl := (cal.unique task other).2
    obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal K).mem aw) su sb
    obtain rfl := (fn0_function_l K sf).1.2 _ _ _ aD bB
    exact ⟨qD,rfl⟩
  have none z q : ∀ D, GhUBMeetTask (M:=M) w d o P i s D → M.mem z D ∧ z=q :=
    fun D h => (has ⟨D,h⟩).elim
  by_cases active : ∃ y, GhUBClosureTask (M:=M) w d o f i s y
  · obtain ⟨z,v,u,task,read,uz⟩ := active
    refine ⟨z,p,ff.output_mem_of_pairMember uz,hp,fun _ h => h,?_,none z p⟩
    rintro y ⟨b,t,other,read',ty⟩
    obtain rfl := (cal.unique task other).1
    obtain ⟨_,_,fu⟩ := (words u).mp (ff.input_mem_of_pairMember uz)
    obtain ⟨_,_,ft⟩ := (words t).mp (ff.input_mem_of_pairMember ty)
    obtain rfl := fu.1.1.eq_of_pairMember_iff Z.1 ft.1.1
      (fun n x => (read n x).trans (read' n x).symm)
    exact ff.1.2 _ _ _ ty uz
  exact ⟨p,p,py p hp,hp,fun _ h => h,fun y h => (active ⟨y,h⟩).elim,none p p⟩

set_predicate GhUBAdvance / ghUBAdvance_m (w d o f P Y a b) in M using Z.1 :=
  ⟪∃ s p t q z, ∃ n ∈ w, ∃ m ∈ w, kpair0_sat_l(a,s,p) ∧ kpair0_sat_l(b,t,q) ∧
    Fn0_d(n,Y,s) ∧ Fn0_d(m,Y,t) ∧ KP.succ0_sat_l(m,n) ∧ s ⊆ t ∧
    rd_entry0_sat_l(n,z,t) ∧ GhUBResponse(w,d,o,f,P,n,s,z,q)⟫

structure GhUBMeetingArena (w d o f P Y X T S F E r : M.Domain) : Prop where
  arena : Arena (M:=M) X T S F E r
  root : I.Codes r o X
  edge : ∀ a b, Entry_d M a b E → GhUBAdvance (M:=M) w d o f P Y a b
  site : ∀ a x, Entry_d M a x F → ∃ s p, I.Codes a s p ∧ M.mem x p

include hw zero ow cal words ff pos py in
set_option maxHeartbeats 2000000 in
theorem gh_ub_meeting_arena (ne : ∃ x, M.mem x X) :
    ∃ S F E r, GhUBMeetingArena Z w d o f P Y X T S F E r := by
  obtain ⟨S,prod⟩ := ZF.exists_cartesianProduct Z I W P
  obtainₛ B,bu := ⟪S ∪ X⟫
  obtainₛ F,_rf,fr := ⟪a,x ∈ B | ∃ s p, kpair0_sat_l(a,s,p) ∧ x ∈ p⟫ using I
  obtainₛ E,_re,er := ⟪a,b ∈ S | GhUBAdvance(w,d,o,f,P,Y,a,b)⟫ using I
  obtain ⟨r,root⟩ := I.total o X
  have xp : M.mem X P := (pos.carrier X).mpr ⟨pos.top.1.1,ne⟩
  have rs : M.mem r S := (prod r).mpr
    ⟨o,(words o).mpr ⟨o,ow,fn0_function_l K (gh_empty_word zero Y)⟩,X,xp,root⟩
  have see {a s p : M.Domain} (as' : M.mem a S) (ap : I.Codes a s p) (hp : M.mem p P) (x : M.Domain) :
      Entry_d M a x F ↔ M.mem x p := by
    constructor
    · intro ax
      obtain ⟨_,_,_,_,pa,xp'⟩ := (fr a x).mp ax
      exact (I.injective pa ap).2 ▸ xp'
    intro hx
    exact (fr a x).mpr ⟨(bu a).mpr (.inl as'),(bu x).mpr (.inr (pos.subset hp x hx)),s,p,ap,hx⟩
  refine ⟨S,F,E,r,⟨rs,fun x => (see rs root xp x).symm,?_,?_⟩,root,
    fun a b ab => ((er a b).mp ab).2.2,fun a x ax => ((fr a x).mp ax).2.2⟩
  · intro a ha
    obtain ⟨s,_,p,hp,pa⟩ := (prod a).mp ha
    exact ⟨p,((pos.carrier p).mp hp).1,((pos.carrier p).mp hp).2,fun x => (see ha pa hp x).symm⟩
  intro a ha O ot on' below
  obtain ⟨s,sw,p,hp,pa⟩ := (prod a).mp ha
  obtain ⟨n,nw,sf⟩ := (words s).mp sw
  obtain ⟨m,succ,mw⟩ := hw.1.2 _ nw
  obtain ⟨z,q,zy,qp,qo,resp⟩ :=
    gh_ub_response Z hw zero cal words ff py ((pos.carrier O).mpr ⟨ot,on'⟩) (fn0_of_function_l K sf)
  obtain ⟨t,tf,st,nz⟩ := gh_play_append Z ((hw.isOrdinal K).mem nw) succ (fn0_of_function_l K sf) zy
  obtain ⟨b,pb⟩ := I.total t q
  have bs : M.mem b S := (prod b).mpr ⟨t,(words t).mpr ⟨m,mw,fn0_function_l K tf⟩,q,qp,pb⟩
  have under x (bx : Entry_d M b x F) := qo x ((see bs pb qp x).mp bx)
  exact ⟨b,bs,⟨(er a b).mpr ⟨ha,bs,s,p,t,q,z,n,nw,m,mw,pa,pb,fn0_of_function_l K sf,tf,
    succ,st,nz,resp⟩,fun x bx => below x (under x bx)⟩,under⟩

#print axioms gh_ub_meeting_arena
end UltimateL.Intro.RankMarker
