import UBStrongCodeRelabel
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2400000

theorem vp_relabel_output_forward {Q δ f C B L z E T C' B' L' z' E' T' P P' y : M.Domain}
    (fb : M.IsSetBijectionFromTo J f Q δ)
    (rel : VpRelabelCode f C B L z E T C' B' L' z' E' T')
    (ps : M.MemberSubset P Q) (ps' : M.MemberSubset P' δ)
    (range : ∀ q r,Rd_entry_d q r f → (M.mem q P ↔ M.mem r P'))
    (out : VpGameOutput C B L z E T P y) : VpGameOutput C' B' L' z' E' T' P' y := by
  obtain ⟨H,filter,hits,output⟩ := out
  obtainₛ F,fl := ⟪r ∈ δ | ∃ q ∈ H,rd_entry0_sat_l(q,r,f)⟫
  have read q r (qr : Rd_entry_d q r f) : M.mem q H ↔ M.mem r F := by
    exact ⟨fun qH=>(fl r).mpr ⟨fb.1.1.output_mem_of_pairMember qr,q,qH,qr⟩,
      fun rF=>by obtain ⟨_,q',q'H,q'r⟩ := (fl r).mp rF; exact fb.1.2 q' q r q'r qr ▸ q'H⟩
  have pull r (rF : M.mem r F) : ∃ q,M.mem q H ∧ Rd_entry_d q r f := ((fl r).mp rF).2
  have lift q (qH : M.mem q H) : ∃ r,M.mem r F ∧ Rd_entry_d q r f := by
    obtain ⟨r,_,qr⟩ := fb.1.1.2.2 q (ps q (filter.2.1 q qH).2.1)
    exact ⟨r,(read q r qr).mp qH,qr⟩
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · obtain ⟨q,qH,qC⟩ := filter.1
    obtain ⟨r,rF,qr⟩ := lift q qH
    exact ⟨r,rF,(rel.cond q r qr).mp qC⟩
  · intro r rF
    obtain ⟨q,qH,qr⟩ := pull r rF
    obtain ⟨qc,qp,qn⟩ := filter.2.1 q qH
    refine ⟨(rel.cond q r qr).mp qc,(range q r qr).mp qp,?_⟩
    intro eq
    have re := Z.1.eq_of_same_members r z' eq
    have qz := fb.1.2 q z z' (re ▸ qr) rel.zero
    exact qn (qz ▸ fun _=>Iff.rfl)
  · intro r rF t tP ht
    obtain ⟨tc,tn,rt⟩ := ht
    obtain ⟨q,qH,qr⟩ := pull r rF
    obtain ⟨s,sQ,st⟩ := fb.2 t (ps' t tP)
    have sc := (rel.cond s t st).mpr tc
    have sp := (range s t st).mpr tP
    have sn : ¬ M.SameMembers s z := fun eq=>tn (fb.1.1.1.2 z t z'
      ((Z.1.eq_of_same_members s z eq) ▸ st) rel.zero ▸ fun _=>Iff.rfl)
    have sH := filter.2.2.1 q qH s sp ⟨sc,sn,(rel.order q s r t qr st).mpr rt⟩
    exact (read s t st).mp sH
  · intro r rF t tF
    obtain ⟨q,qH,qr⟩ := pull r rF
    obtain ⟨s,sH,st⟩ := pull t tF
    obtain ⟨u,uH,uq,us⟩ := filter.2.2.2 q qH s sH
    obtain ⟨v,vF,uv⟩ := lift u uH
    exact ⟨v,vF,(rel.order u q v r uv qr).mp uq,(rel.order u s v t uv st).mp us⟩
  · intro r rB rP
    obtain ⟨q,qQ,qr⟩ := fb.2 r (ps' r rP)
    obtain ⟨s,sH,qs⟩ := hits q ((rel.dense q r qr).mpr rB) ((range q r qr).mpr rP)
    obtain ⟨t,tF,st⟩ := lift s sH
    exact ⟨t,tF,(rel.incidence q s r t qr st).mp qs⟩
  · intro k
    refine (output k).trans ⟨?_,?_⟩
    · rintro ⟨q,qH,qk⟩
      obtain ⟨r,rF,qr⟩ := lift q qH
      exact ⟨r,rF,(rel.digits q r k qr).mp qk⟩
    · rintro ⟨r,rF,rk⟩
      obtain ⟨q,qH,qr⟩ := pull r rF
      exact ⟨q,qH,(rel.digits q r k qr).mpr rk⟩

theorem vp_relabel_output_equiv {Q δ f C B L z E T C' B' L' z' E' T' P P' y : M.Domain}
    (fb : M.IsSetBijectionFromTo J f Q δ)
    (rel : VpRelabelCode f C B L z E T C' B' L' z' E' T')
    (ps : M.MemberSubset P Q) (ps' : M.MemberSubset P' δ)
    (range : ∀ q r,Rd_entry_d q r f → (M.mem q P ↔ M.mem r P')) :
    VpGameOutput C B L z E T P y ↔ VpGameOutput C' B' L' z' E' T' P' y := by
  obtain ⟨g,gb,gr⟩ := ZF.exists_inverseBijectionWithPairs Z J fb
  have rel' : VpRelabelCode g C' B' L' z' E' T' C B L z E T :=
    ⟨fun r q rq=>(rel.cond q r ((gr r q).mp rq)).symm,
      fun r q rq=>(rel.dense q r ((gr r q).mp rq)).symm,
      (gr z' z).mpr rel.zero,
      fun r t q s rq ts=>(rel.order q s r t ((gr r q).mp rq) ((gr t s).mp ts)).symm,
      fun r t q s rq ts=>(rel.incidence q s r t ((gr r q).mp rq) ((gr t s).mp ts)).symm,
      fun r q k rq=>(rel.digits q r k ((gr r q).mp rq)).symm⟩
  exact ⟨vp_relabel_output_forward Z fb rel ps ps' range,
    vp_relabel_output_forward Z gb rel' ps' ps (fun r q rq=>(range q r ((gr r q).mp rq)).symm)⟩

#print axioms vp_relabel_output_equiv
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
