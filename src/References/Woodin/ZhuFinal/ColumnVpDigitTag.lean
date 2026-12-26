import ColumnVpBadODFunction
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure PlainClock (w L H : M.Domain) : Prop where
  left : M.IsSetInjectionFromTo J L w w
  right : M.IsSetInjectionFromTo J H w w
  disjoint : ∀ i j n,Rd_entry_d i n L→Rd_entry_d j n H→False
  cover : ∀ n,M.mem n w→∃i,M.mem i w∧(Rd_entry_d i n L∨Rd_entry_d i n H)

theorem plain_clock_exists {w : M.Domain} (hw : M.IsOmega w) : ∃ L H,PlainClock Z w L H := by
  obtain ⟨L,H,t⟩ := turns_exist Z hw
  exact ⟨L,H,t.left,t.right,fun i j n il jh=>t.odd j n jh (t.even i n il),t.cover⟩

set_predicate VpDigitTag / vpDigitTag_m (w L H o r x n v) in M :=
  ⟪(∀i∈w,∀j∈w,∀m∈w,rd_entry0_sat_l(i,j,L)→rd_entry0_sat_l(i,m,x)→rd_entry0_sat_l(j,m,r)) ∧
    (∀j∈w,rd_entry0_sat_l(o,j,H)→rd_entry0_sat_l(j,n,r)) ∧
    (∀i∈w,∀j∈w,i≠o→rd_entry0_sat_l(i,j,H)→rd_entry0_sat_l(j,v,r))⟫

theorem vpDigitTag_delta {d} (w L H o r x n v : Term d) : (vpDigitTag_m w L H o r x n v).IsDelta0 := by
  exact .conj (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))
    (.conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
      (.forallMem _ (.forallMem _ (.imp (.neg (.atom _ _ _)) (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

theorem digit_tag_exists {w L H o x n v : M.Domain}
    (clock : PlainClock Z w L H) (_ow : M.mem o w) (nw : M.mem n w) (vw : M.mem v w)
    (xf : M.IsSetFunctionFromTo J x w w) : ∃ r,Fn0_d w w r ∧ VpDigitTag (M:=M) w L H o r x n v := by
  obtainₛ (point) r,rf,rr := ⟪j∈w ↦ a∈w |
    (∃i,rd_entry0_sat_l(i,j,L)∧rd_entry0_sat_l(i,a,x)) ∨
    (rd_entry0_sat_l(o,j,H)∧a=n) ∨
    (∃i, i≠o∧rd_entry0_sat_l(i,j,H)∧a=v)⟫ using J
  case value =>
    intro j jw
    obtain ⟨i,iw,ij|ij⟩ := clock.cover j jw
    · obtain ⟨a,aw,ia⟩ := xf.2.2 i iw
      refine ⟨a,aw,.inl ⟨i,ij,ia⟩,?_⟩
      rintro b (⟨k,kj,kb⟩|⟨oj,_⟩|⟨k,_,kj,_⟩)
      · have eq := clock.left.2 i k j ij kj
        subst k
        exact xf.1.2 i a b ia kb
      · exact (clock.disjoint i o j ij oj).elim
      · exact (clock.disjoint i k j ij kj).elim
    · by_cases eq : i=o
      · subst i
        refine ⟨n,nw,.inr (.inl ⟨ij,rfl⟩),?_⟩
        rintro b (⟨k,kj,_⟩|⟨_,bn⟩|⟨k,ne,kj,_⟩)
        · exact (clock.disjoint k o j kj ij).elim
        · exact bn.symm
        · exact (ne (clock.right.2 k o j kj ij)).elim
      · refine ⟨v,vw,.inr (.inr ⟨i,eq,ij,rfl⟩),?_⟩
        rintro b (⟨k,kj,_⟩|⟨oj,_⟩|⟨k,_,kj,bv⟩)
        · exact (clock.disjoint k i j kj ij).elim
        · exact (eq (clock.right.2 i o j ij oj)).elim
        · exact bv.symm
  exact ⟨r,fn0_of_function_l K rf,fun i iw j jw m mw ij im=>(rr j m).mpr ⟨jw,.inl ⟨i,ij,im⟩⟩,
    fun j jw oj=>(rr j n).mpr ⟨jw,.inr (.inl ⟨oj,rfl⟩)⟩,
    fun i iw j jw no ij=>(rr j v).mpr ⟨jw,.inr (.inr ⟨i,fun eq=>no (eq ▸ fun _=>Iff.rfl),ij,rfl⟩)⟩⟩

theorem digit_tag_injective {w L H o b r x x' n n' v v' : M.Domain}
    (clock : PlainClock Z w L H) (ow : M.mem o w) (bw : M.mem b w) (bo : b≠o)
    (rf : M.IsSetFunctionFromTo J r w w) (xf : M.IsSetFunctionFromTo J x w w) (xf' : M.IsSetFunctionFromTo J x' w w)
    (tag : VpDigitTag (M:=M) w L H o r x n v)
    (tag' : VpDigitTag (M:=M) w L H o r x' n' v') : x=x'∧n=n'∧v=v' := by
  refine ⟨?_,?_,?_⟩
  · apply (fn0_of_function_l K xf).ext_l Z.1 (fn0_of_function_l K xf')
    intro i iw
    obtain ⟨j,jw,ij⟩ := clock.left.1.2.2 i iw
    obtain ⟨a,aw,ia⟩ := xf.2.2 i iw
    obtain ⟨a',a'w,ia'⟩ := xf'.2.2 i iw
    exact ⟨a,ia,(rf.1.2 j a' a (tag'.1 i iw j jw a' a'w ij ia') (tag.1 i iw j jw a aw ij ia)) ▸ ia'⟩
  · obtain ⟨j,jw,oj⟩ := clock.right.1.2.2 o ow
    exact rf.1.2 j n n' (tag.2.1 j jw oj) (tag'.2.1 j jw oj)
  · obtain ⟨j,jw,bj⟩ := clock.right.1.2.2 b bw
    have no : ¬M.SameMembers b o := fun e=>bo (Z.1.eq_of_same_members b o e)
    exact rf.1.2 j v v' (tag.2.2 b bw j jw no bj) (tag'.2.2 b bw j jw no bj)

#print axioms digit_tag_exists
#print axioms digit_tag_injective
end UltimateL.RouteCol
