import UltimateL_WoodinIssue30Rigidity

/-!
# Issue 30: typed S-nodes and coherence of old streams

Typing is local, not an assumption about any generic extension or
the existence of a projected real. It reads exactly the finite
Kuratowski records used at the marked endpoint.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Plate / issue30Plate_m (w n A R F) in M using I, Z.1 :=
  ⟪A ⊆ n ∧ Formula.satisfies_isRelation_iff(R) ∧
    (∀ i j, entry_sat_l(i,j,R) → i ∈ A ∧ j ∈ A) ∧
    (∀ i ∈ A, ¬ entry_sat_l(i,i,R)) ∧
    (∀ i ∈ A, ∀ j ∈ A, Formula.satisfies_extensionalEq_iff_eq(i,j) ∨
      entry_sat_l(i,j,R) ∨ entry_sat_l(j,i,R)) ∧
    (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, entry_sat_l(i,j,R) → entry_sat_l(j,k,R) → entry_sat_l(i,k,R)) ∧
    Formula.satisfies_isFunction_iff(F) ∧ Formula.satisfies_isDomain_iff(A,F) ∧
    (∀ i z, entry_sat_l(i,z,F) → Formula.satisfies_isFunctionFromTo_iff(z,n,w))⟫

set_predicate Issue30Typed / issue30Typed_m (w S) in M using Z, I, Z.1, (ZF.modelsKP Z) :=
  ⟪∀ t ∈ S, ∀ n ∈ w, ∀ x r A R F,
     Issue30Pack(t,x,r,A,R,F) → Issue30Width(n,x) →
       Formula.satisfies_isFunctionFromTo_iff(x,n,w) ∧
       Formula.satisfies_isFunction_iff(r) ∧ Formula.satisfies_isDomain_iff(n,r) ∧
       (∀ i α, entry_sat_l(i,α,r) → KP.ord0_sat_l(α)) ∧ Issue30Plate(w,n,A,R,F)⟫

set_predicate Issue30Level / issue30Level_m (n t) in M :=
  ⟪∃ x r A R F, Issue30Pack(t,x,r,A,R,F) ∧ Issue30Width(n,x)⟫

theorem issue30_level_read {n t x r A R F : M.Domain}
    (lev : Issue30Level (M:=M) n t) (pack : Issue30Pack (M:=M) t x r A R F) :
    Issue30Width (M:=M) n x := by
  obtain ⟨_,_,_,_,_,p,h⟩ := lev
  exact (issue30_pack_inj p pack).1 ▸ h

theorem issue30_extends_refl {w S n t : M.Domain}
    (typed : Issue30Typed Z w S) (nw : M.mem n w) (ts : M.mem t S)
    (lev : Issue30Level (M:=M) n t) : Issue30Extends (M:=M) n t t := by
  obtain ⟨x,r,A,R,F,p,h⟩ := lev
  obtain ⟨_,_,_,_,_,_,_,_,_,_,fn,_⟩ := typed t ts n nw x r A R F p h
  refine ⟨x,r,A,R,F,x,r,A,R,F,p,p,fun _ z => z,fun _ z => z,fun _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl,?_⟩
  intro i _ a b ia ib
  obtain rfl := fn.2 i a b ia ib
  exact fun _ z => z

theorem issue30_extends_trans {w S n m t s u : M.Domain}
    (typed : Issue30Typed Z w S) (nw : M.mem n w) (mw : M.mem m w)
    (ts : M.mem t S) (ss : M.mem s S) (nt : Issue30Level (M:=M) n t)
    (ms : Issue30Level (M:=M) m s) (sub : M.MemberSubset n m)
    (l : Issue30Extends (M:=M) n t s) (r : Issue30Extends (M:=M) m s u) :
    Issue30Extends (M:=M) n t u := by
  obtain ⟨x,p,A,R,F,y,q,B,T,D,h,j,xy,pq,ab,rt,fd⟩ := l
  obtain ⟨_,_,_,_,_,z,e,C,W,K,j',k,yz,qe,bc,tw,dk⟩ := r
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj j j'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,df,_⟩ :=
    typed t ts n nw x p A R F h (issue30_level_read nt h)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,dd,_⟩ :=
    typed s ss m mw _ _ _ _ _ j (issue30_level_read ms j)
  refine ⟨x,p,A,R,F,z,e,C,W,K,h,k,fun a ha => yz a (xy a ha),
    fun a ha => qe a (pq a ha),fun i hi => (ab i hi).trans (bc i (sub i hi)),
    fun i hi a ha => (rt i hi a ha).trans (tw i (sub i hi) a (sub a ha)),?_⟩
  intro i hi a c ia ic
  obtain ⟨b,ib⟩ := (dd i).mp ((ab i hi).mp ((df i).mpr ⟨a,ia⟩))
  exact fun v hv => dk i (sub i hi) b c ib ic v (fd i hi a b ia ib v hv)

set_predicate Issue30At / issue30At_m (f i n t s u v) in M :=
  ⟪∃ x, entry_sat_l(i,x,f) ∧ Issue30Pack(x,n,t,s,u,v)⟫

set_predicate Issue30Ahead / issue30Ahead_m (n t s u v m r q l k) in M :=
  ⟪n ⊆ m ∧ u ⊆ l ∧ v ⊆ k ∧ Issue30Extends(n,t,r) ∧ Issue30Extends(n,s,q)⟫

theorem issue30_at_unique {f i n t s u v m r q l k : M.Domain} (fn : Structure.IsSetFunction I f)
    (h : Issue30At (M:=M) f i n t s u v) (h' : Issue30At (M:=M) f i m r q l k) :
    n = m ∧ t = r ∧ s = q ∧ u = l ∧ v = k := by
  obtain ⟨x,ix,px⟩ := h
  obtain ⟨y,iy,py⟩ := h'
  obtain rfl := fn.2 i x y ix iy
  exact issue30_pack_inj px py


structure Issue30Trail (w S L a b d X f : M.Domain) : Prop where
  pool : Issue30Pool (M:=M) w S L X
  fn : Structure.IsSetFunctionFromTo I f w X
  step : ∀ i j x y, M.SuccessorOf j i → Entry_d M i x f → Entry_d M j y f →
      Issue30BadStep (M:=M) a b d x y

section
variable {w S L a b d X f : M.Domain} (path : Issue30Trail Z w S L a b d X f)
include path

theorem issue30_row {i : M.Domain} (iw : M.mem i w) :
    ∃ n t s u v, Issue30At (M:=M) f i n t s u v := by
  obtain ⟨x,hx,ix⟩ := path.fn.2.2 i iw
  obtain ⟨n,_,t,_,s,_,u,_,v,_,p⟩ := (path.pool x).mp hx
  exact ⟨n,t,s,u,v,x,ix,p⟩

theorem issue30_row_info (hw : M.IsOmega w) {i n t s u v : M.Domain}
    (atI : Issue30At (M:=M) f i n t s u v) :
    M.mem n w ∧ M.mem t S ∧ M.mem s S ∧ M.mem u L ∧ M.mem v L ∧
      Issue30Level (M:=M) n t ∧ Issue30Level (M:=M) n s ∧
      Issue30Clash (M:=M) a b d n t s u v := by
  obtain ⟨x,ix,px⟩ := atI
  obtain ⟨j,su,jw⟩ := hw.1.2 i (path.fn.input_mem_of_pairMember ix)
  obtain ⟨y,_,jy⟩ := path.fn.2.2 j jw
  obtain ⟨_,nw,_,ts,_,ss,_,ul,_,vl,p⟩ := (path.pool x).mp (path.fn.output_mem_of_pairMember ix)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj p px
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,_,_,_,_,_,cl⟩ := path.step i j x y su ix jy
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj r px
  have cuts := cl
  obtain ⟨_,_,_,_,_,h,p₁,A,R,F,p₂,B,T,D,_,_,_,_,left,right,width,_⟩ := cuts
  exact ⟨nw,ts,ss,ul,vl,⟨h,p₁,A,R,F,left,width⟩,⟨h,p₂,B,T,D,right,width⟩,cl⟩

theorem issue30_row_step {i n t s u v j m r q l k : M.Domain}
    (su : M.SuccessorOf j i) (atI : Issue30At (M:=M) f i n t s u v)
    (atJ : Issue30At (M:=M) f j m r q l k) :
    M.mem n m ∧ M.MemberSubset u l ∧ M.MemberSubset v k ∧
      Issue30Extends (M:=M) n t r ∧ Issue30Extends (M:=M) n s q := by
  obtain ⟨x,ix,px⟩ := atI
  obtain ⟨y,jy,py⟩ := atJ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q',nm,ul,vk,tr,sq,_⟩ := path.step i j x y su ix jy
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj p px
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj q' py
  exact ⟨nm,ul,vk,tr,sq⟩

end

#print axioms issue30_extends_trans
#print axioms issue30_row_info
#print axioms issue30_row_step
end UltimateL.Intro.WeakCollapse
