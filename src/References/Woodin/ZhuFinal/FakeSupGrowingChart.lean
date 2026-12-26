import FakeSupPlug
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

set_predicate GhPrepended / ghPrepended_m (w z a t c) in M :=
  ⟪rd_entry0_sat_l(z,a,c) ∧ Shift(w,c,t)⟫

theorem prepended_unique {w R z a t c d : M.Domain}
    (real:Baire_d J w R) (ze:∀ v,¬M.mem v z) (_zw:M.mem z w)
    (tr:M.mem t R) (cr:M.mem c R) (dr:M.mem d R)
    (one:GhPrepended w z a t c) (two:GhPrepended w z a t d) : c=d := by
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 c).mp cr)) (fn0_of_function_l K ((real.2 d).mp dr))
  intro i iw
  by_cases ez:i=z
  · exact ⟨a,ez.symm ▸ one.1,ez.symm ▸ two.1⟩
  · have ne : ∃ v,M.mem v i := Classical.byContradiction fun no=>
      ez (Z.1.eq_of_same_members i z fun v=>iff_of_false (fun h=>no ⟨v,h⟩) (ze v))
    obtain ⟨p,pw,pi⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z iw ne
    obtain ⟨v,vw,pv⟩ := ((real.2 t).mp tr).2.2 p pw
    exact ⟨v,(one.2 p pw i iw pi v vw).mp pv,(two.2 p pw i iw pi v vw).mp pv⟩

theorem prepend_contracts {w R z a t t' c c' p q : M.Domain}
    (real:Baire_d J w R) (ze:∀ v,¬M.mem v z)
    (_tr:M.mem t R) (_t'r:M.mem t' R) (cr:M.mem c R) (_c'r:M.mem c' R)
    (pw:M.mem p w) (pq:M.SuccessorOf q p)
    (one:GhPrepended w z a t c) (two:GhPrepended w z a t' c') (near:Initial p t t') :
    Initial q c c' := by
  obtain ⟨q',pq',q'w⟩ := real.1.1.2 p pw
  have qw := (pq'.eq Z.1 pq) ▸ q'w
  intro i iq v iv
  have iw := (real.1.isOrdinal K).transitive q qw i iq
  by_cases ez:i=z
  · subst i
    exact (((real.2 c).mp cr).1.2 z a v one.1 iv) ▸ two.1
  · have ne : ∃ v,M.mem v i := Classical.byContradiction fun no=>
      ez (Z.1.eq_of_same_members i z fun v=>iff_of_false (fun h=>no ⟨v,h⟩) (ze v))
    obtain ⟨k,kw,ki⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z iw ne
    have kp : M.mem k p := ((pq i).mp iq).elim
      (fun ip=>(real.1.members_areOrdinals K p pw).transitive i ip k ki.predecessor_mem)
      (fun eq=>(Z.1.eq_of_same_members i p eq) ▸ ki.predecessor_mem)
    have vw := ((real.2 c).mp cr).output_mem_of_pairMember iv
    exact (two.2 k kw i iw ki v vw).mp (near k kp v ((one.2 k kw i iw ki v vw).mpr iv))

set_predicate GhTailCompose / ghTailCompose_m (w R z a f g) in M using J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,R,R) ∧
    ∀ t∈R,∀ u∈R,rd_entry0_sat_l(t,u,g) ↔
      ∃ c∈R,GhPrepended(w,z,a,t,c) ∧ rd_entry0_sat_l(c,u,f)⟫

theorem compose_prepended {w R z a f : M.Domain}
    (real:Baire_d J w R) (ze:∀ v,¬M.mem v z) (zw:M.mem z w) (aw:M.mem a w)
    (nd:GhNoDelay Z w R f) : ∃ g,GhTailCompose Z w R z a f g ∧ GhOneDelay Z w R g := by
  obtainₛ (point) g,gf,read := ⟪t∈R ↦ u∈R | ∃ c∈R,
    GhPrepended(w,z,a,t,c) ∧ rd_entry0_sat_l(c,u,f)⟫ using J
  case value =>
    intro t tr
    obtain ⟨c,cr,za,ct⟩ := prepend_real Z real ze aw tr
    obtain ⟨u,ur,cu⟩ := nd.1.2.2 c cr
    refine ⟨u,ur,⟨c,cr,⟨za,ct⟩,cu⟩,?_⟩
    rintro v ⟨d,dr,pr,dv⟩
    obtain rfl := prepended_unique Z real ze zw tr cr dr ⟨za,ct⟩ pr
    exact nd.1.1.2 c u v cu dv
  have comp : GhTailCompose Z w R z a f g := ⟨gf,fun t tr u _=>(read t u).trans (and_iff_right tr)⟩
  refine ⟨g,comp,gf,?_⟩
  intro p pw q qw pq t tr t' t'r u ur u' u'r tu t'u' near
  obtain ⟨c,cr,prep,cu⟩ := (comp.2 t tr u ur).mp tu
  obtain ⟨c',c'r,prep',c'u'⟩ := (comp.2 t' t'r u' u'r).mp t'u'
  exact nd.2 q qw c cr c' c'r u ur u' u'r cu c'u' (prepend_contracts Z real ze tr t'r cr c'r pw pq prep prep' near)

set_predicate GhTailTableRow / ghTailTableRow_m (w R z y Y E i g) in M using Z,J :=
  ⟪∃ a∈w,∃ f∈Y,rd_entry0_sat_l(i,a,y) ∧ rd_entry0_sat_l(i,f,E) ∧ GhTailCompose(w,R,z,a,f,g)⟫

theorem growing_tail_chart {w R Y E y : M.Domain}
    (real:Baire_d J w R) (yr:M.mem y R) (space:M.IsFunctionSpace J Y R R)
    (ef:M.IsSetFunctionFromTo J E w Y)
    (all:∀ i f,Rd_entry_d i f E→GhNoDelay Z w R f) :
    ∃ z L,M.mem z w ∧ (∀ v,¬M.mem v z) ∧ M.IsSetFunctionFromTo J L w R ∧
      ∀ i j f t u a,M.SuccessorOf j i→Rd_entry_d i f E→
        Rd_entry_d i u L→Rd_entry_d j t L→Rd_entry_d i a y→
        ∃ c,M.mem c R ∧ GhPrepended w z a t c ∧ Rd_entry_d c u f := by
  obtain ⟨z,ze,zw⟩ := real.1.1.1
  obtainₛ (point) G,gf,gr := ⟪i∈w ↦ g∈Y | GhTailTableRow(w,R,z,y,Y,E,i,g)⟫ using J
  case value =>
    intro i iw
    obtain ⟨a,aw,ia⟩ := ((real.2 y).mp yr).2.2 i iw
    obtain ⟨f,fy,if'⟩ := ef.2.2 i iw
    obtain ⟨g,comp,slow⟩ := compose_prepended Z real ze zw aw (all i f if')
    refine ⟨g,(space g).mpr slow.1,⟨a,aw,f,fy,ia,if',comp⟩,?_⟩
    rintro h ⟨b,bw,f',f'y,ib,if'',comp'⟩
    obtain rfl := ((real.2 y).mp yr).1.2 i a b ia ib
    obtain rfl := ef.1.2 i f f' if' if''
    apply comp.1.1.1.eq_of_pairMember_iff Z.1 comp'.1.1.1
    intro t u
    exact ⟨fun tu=>(comp'.2 t (comp.1.input_mem_of_pairMember tu) u (comp.1.output_mem_of_pairMember tu)).mpr
      ((comp.2 t (comp.1.input_mem_of_pairMember tu) u (comp.1.output_mem_of_pairMember tu)).mp tu),
      fun tu=>(comp.2 t (comp'.1.input_mem_of_pairMember tu) u (comp'.1.output_mem_of_pairMember tu)).mpr
      ((comp'.2 t (comp'.1.input_mem_of_pairMember tu) u (comp'.1.output_mem_of_pairMember tu)).mp tu)⟩
  have slow i g (ig:Rd_entry_d i g G) : GhOneDelay Z w R g := by
    obtain ⟨_,a,aw,f,_,ia,if',comp⟩ := (gr i g).mp ig
    obtain ⟨h,hcomp,hslow⟩ := compose_prepended Z real ze zw aw (all i f if')
    have eq : g=h := comp.1.1.1.eq_of_pairMember_iff Z.1 hcomp.1.1.1 (fun t u=>⟨fun tu=>
      (hcomp.2 t (comp.1.input_mem_of_pairMember tu) u (comp.1.output_mem_of_pairMember tu)).mpr
      ((comp.2 t (comp.1.input_mem_of_pairMember tu) u (comp.1.output_mem_of_pairMember tu)).mp tu),
      fun tu=>(comp.2 t (hcomp.1.input_mem_of_pairMember tu) u (hcomp.1.output_mem_of_pairMember tu)).mpr
      ((hcomp.2 t (hcomp.1.input_mem_of_pairMember tu) u (hcomp.1.output_mem_of_pairMember tu)).mp tu)⟩)
    exact eq.symm ▸ hslow
  obtain ⟨L,lf,eqn⟩ := gh_solve_response_equations Z real gf (fun i g ig=>(slow i g ig).1)
    (fun i g p q t t' u u' ig pw pq tu t'u' near =>
      (slow i g ig).2 p pw q (show M.mem q w from by
        obtain ⟨s,ps,sw⟩ := real.1.1.2 p pw
        exact (ps.eq Z.1 pq) ▸ sw) pq
        t ((slow i g ig).1.input_mem_of_pairMember tu)
        t' ((slow i g ig).1.input_mem_of_pairMember t'u')
        u ((slow i g ig).1.output_mem_of_pairMember tu)
        u' ((slow i g ig).1.output_mem_of_pairMember t'u') tu t'u' near)
  refine ⟨z,L,zw,ze,lf,fun i j f t u a ij if' iu jt ia=>?_⟩
  obtain ⟨g,gy,ig⟩ := gf.2.2 i (ef.input_mem_of_pairMember if')
  obtain ⟨_,b,_,h,_,ib,ih,comp⟩ := (gr i g).mp ig
  obtain rfl := ((real.2 y).mp yr).1.2 i a b ia ib
  obtain rfl := ef.1.2 i f h if' ih
  have tr := lf.output_mem_of_pairMember jt
  obtain ⟨u',u'R,tu'⟩ := comp.1.2.2 t tr
  have iu' := eqn i j g t u' ij ig jt tu'
  obtain rfl := lf.1.2 i u u' iu iu'
  exact (comp.2 t tr u u'R).mp tu'

/-- Growing-prefix back-diagonal: for actual nonexpansive tail maps E,
all adjacent sections can be matched with a simultaneous actual real
sequence whose ith member agrees with the specified real y through i.
This is the core limit construction for the universal-real quantifier. -/
theorem growing_prefix_chart {w R Y E y : M.Domain}
    (real:Baire_d J w R) (yr:M.mem y R) (space:M.IsFunctionSpace J Y R R)
    (ef:M.IsSetFunctionFromTo J E w Y)
    (all:∀ i f,Rd_entry_d i f E→GhNoDelay Z w R f) :
    ∃ L H,M.IsSetFunctionFromTo J L w R ∧ M.IsSetFunctionFromTo J H w R ∧
      (∀ i t r,Rd_entry_d i t L→Rd_entry_d i r H→GhPlug Z w i y t r) ∧
      (∀ i j f t u r s,M.SuccessorOf j i→Rd_entry_d i f E→
        Rd_entry_d i u L→Rd_entry_d j t L→Rd_entry_d i r H→Rd_entry_d j s H→
        ∃ c,M.mem c R∧GhPlug Z w i y c s∧Rd_entry_d c u f) := by
  obtain ⟨z,L,zw,ze,lf,eqn⟩ := growing_tail_chart Z real yr space ef all
  obtainₛ (point) H,hf,hr := ⟪i∈w ↦ r∈R | r∈R ∧ ∃ t∈R,rd_entry0_sat_l(i,t,L) ∧ GhPlug(w,i,y,t,r)⟫ using J
  case total =>
    intro i iw
    obtain ⟨t,tr,it⟩ := lf.2.2 i iw
    obtain ⟨r,rr,p⟩ := plug_exists Z real iw yr tr
    exact ⟨r,rr,t,tr,it,p⟩
  case unique =>
    rintro i iw r s ⟨rr,t,tr,it,p⟩ ⟨sr,t',t'r,it',p'⟩
    obtain rfl := lf.1.2 i t t' it it'
    exact plug_unique Z real iw yr tr rr sr p p' 
  have read i t r (it:Rd_entry_d i t L) (ir:Rd_entry_d i r H) : GhPlug Z w i y t r := by
    obtain ⟨_,_,t',_,it',p⟩ := (hr i r).mp ir
    exact (lf.1.2 i t' t it' it) ▸ p
  refine ⟨L,H,lf,hf,read,fun i j f t u r s ij if' iu jt ir js=>?_⟩
  obtain ⟨a,aw,ia⟩ := ((real.2 y).mp yr).2.2 i (ef.input_mem_of_pairMember if')
  obtain ⟨c,cr,prep,cu⟩ := eqn i j f t u a ij if' iu jt ia
  exact ⟨c,cr,plug_previous Z real (lf.input_mem_of_pairMember iu) (lf.input_mem_of_pairMember jt)
      ij ze zw yr (lf.output_mem_of_pairMember jt) cr (hf.output_mem_of_pairMember js)
      ia prep.1 prep.2 (read j t s jt js),cu⟩

#print axioms growing_tail_chart
#print axioms growing_prefix_chart
end UltimateL.RouteUniform
