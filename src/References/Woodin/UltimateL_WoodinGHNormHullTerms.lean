import UltimateL_WoodinGHNormFiniteProofStock

/-! Real addresses of finite proof trees. A leaf is the pair of the leaf
marker and a real seed name. A binary term carries a different marker,
an internal natural operation index, and the two real child addresses.
No well-order or choice on the reals is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1000000

structure GhNormTermData (M : Structure.{0}) where
  w : M.Domain
  reals : M.Domain
  f : M.Domain
  g : M.Domain
  zero : M.Domain
  leaf : M.Domain
  fork : M.Domain
  base : M.Domain
  seed : M.Domain
  seedNames : M.Domain
  dataPairs : M.Domain
  keys : M.Domain
  ops : M.Domain
  namePairs : M.Domain

set_predicate GhNormDagOp / ghNormDagOp_m (DD keys K i a b y) in M :=
  ⟪∃ p ∈ DD, ∃ q ∈ keys, kpair0_sat_l(p,a,b) ∧ kpair0_sat_l(q,i,p) ∧ rd_entry0_sat_l(q,y,K)⟫

theorem gh_norm_dag_op_delta {n} (DD keys K i a b y : Term n) : (ghNormDagOp_m DD keys K i a b y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))

set_predicate GhNormDagNode / ghNormDagNode_m (P E l r y) in M :=
  ⟪∃ p ∈ P, ∃ t ∈ E, kpair0_sat_l(p,r,y) ∧ kpair0_sat_l(t,l,p)⟫

theorem gh_norm_dag_node_delta {n} (P E l r y : Term n) : (ghNormDagNode_m P E l r y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)))

set_predicate GhNormDagFork / ghNormDagFork_m (w R f g e B q i a b) in M :=
  ⟪∃ h ∈ R, rd_entry0_sat_l(e,i,h) ∧ GhNormFourReal(w,R,f,g,q,B,h,a,b)⟫

theorem gh_norm_dag_fork_delta {n} (w R f g e B q i a b : Term n) :
    (ghNormDagFork_m w R f g e B q i a b).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (gh_norm_successor_pair_delta ..)
    (.conj (gh_norm_successor_pair_delta ..) (gh_norm_successor_pair_delta ..))))))

set_predicate GhNormDagLine / ghNormDagLine_m (w R f g e L B D T FS DD keys K P E l r y) in M :=
  ⟪(y ∈ T ∧ ∃ s ∈ R, GhCodePair(w,f,g,L,s,r) ∧ rd_entry0_sat_l(s,y,FS)) ∨
    (∃ i ∈ w, ∃ a ∈ R, ∃ b ∈ R, GhNormDagFork(w,R,f,g,e,B,r,i,a,b) ∧
      ∃ l₁ ∈ l, ∃ l₂ ∈ l, ∃ x ∈ D, ∃ z ∈ D, GhNormDagNode(P,E,l₁,a,x) ∧
        GhNormDagNode(P,E,l₂,b,z) ∧ GhNormDagOp(DD,keys,K,i,x,z,y))⟫

theorem gh_norm_dag_line_delta {n} (w R f g e L B D T FS DD keys K P E l r y : Term n) :
    (ghNormDagLine_m w R f g e L B D T FS DD keys K P E l r y).IsDelta0 :=
  .disj (.conj (.mem ..) (.existsMem _ (.conj (gh_norm_successor_pair_delta ..) (rd_entry0_delta_l ..))))
    (.existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (gh_norm_dag_fork_delta ..) <|
      .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (gh_norm_dag_node_delta ..) <|
      .conj (gh_norm_dag_node_delta ..) (gh_norm_dag_op_delta ..))

set_predicate GhNormDagValid / ghNormDagValid_m (w R f g e L B D T FS DD keys K P E) in M :=
  ⟪∀ l ∈ w, ∀ r ∈ R, ∀ y ∈ D, GhNormDagNode(P,E,l,r,y) →
    GhNormDagLine(w,R,f,g,e,L,B,D,T,FS,DD,keys,K,P,E,l,r,y)⟫

theorem gh_norm_dag_valid_delta {n} (w R f g e L B D T FS DD keys K P E : Term n) :
    (ghNormDagValid_m w R f g e L B D T FS DD keys K P E).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .forallMem _ <| .imp (gh_norm_dag_node_delta ..) (gh_norm_dag_line_delta ..)

namespace GhNormTermData
variable (P : GhNormTermData M)
abbrev Node := GhNormDagNode (M:=M) P.namePairs
abbrev Apply := GhNormDagOp (M:=M) P.dataPairs P.keys P.ops
abbrev Fork := GhNormDagFork (M:=M) P.w P.reals P.f P.g P.zero P.fork
abbrev Pair := GhCodePair (M:=M) P.w P.f P.g
abbrev Line := GhNormDagLine (M:=M) P.w P.reals P.f P.g P.zero P.leaf P.fork P.base P.seed
  P.seedNames P.dataPairs P.keys P.ops P.namePairs
abbrev Valid := GhNormDagValid (M:=M) P.w P.reals P.f P.g P.zero P.leaf P.fork P.base P.seed
  P.seedNames P.dataPairs P.keys P.ops P.namePairs

structure Correct : Prop where
  real : Baire_d J P.w P.reals
  index : Kc_index_d J P.w P.f P.g
  zw : M.mem P.zero P.w
  left : M.mem P.leaf P.reals
  right : M.mem P.fork P.reals
  distinct : P.leaf≠P.fork
  seedSubset : M.MemberSubset P.seed P.base
  names : GhNormPartialNames (M:=M) P.reals P.seed P.seedNames
  product : M.IsCartesianProduct J P.namePairs P.reals P.base
  single : ∀ i a b x y, M.mem i P.w → M.mem a P.base → M.mem b P.base → M.mem x P.base → M.mem y P.base →
    P.Apply i a b x → P.Apply i a b y → x=y

variable {P}
theorem real_pair (ok : P.Correct Z) {a b : M.Domain} (ar : M.mem a P.reals) (br : M.mem b P.reals) :
    ∃ r, M.mem r P.reals ∧ P.Pair a b r := by
  obtain ⟨r,c⟩ := gh_codePair_exists Z ok.real.1 ok.index
    (fn0_of_function_l K ((ok.real.2 a).mp ar)) (fn0_of_function_l K ((ok.real.2 b).mp br))
  exact ⟨r,(ok.real.2 r).mpr (fn0_function_l K c.1),c⟩

theorem pair_inj (ok : P.Correct Z) {a b c d r : M.Domain} (ar : M.mem a P.reals) (br : M.mem b P.reals)
    (cr : M.mem c P.reals) (dr : M.mem d P.reals) (p : P.Pair a b r) (q : P.Pair c d r) : a=c ∧ b=d :=
  gh_codePair_inj Z ok.index (fn0_of_function_l K ((ok.real.2 a).mp ar)) (fn0_of_function_l K ((ok.real.2 b).mp br))
    (fn0_of_function_l K ((ok.real.2 c).mp cr)) (fn0_of_function_l K ((ok.real.2 d).mp dr)) p q

theorem fork_code (ok : P.Correct Z) {i a b : M.Domain} (iw : M.mem i P.w)
    (ar : M.mem a P.reals) (br : M.mem b P.reals) : ∃ r, M.mem r P.reals ∧ P.Fork r i a b := by
  obtain ⟨h,hf,cst⟩ := fn0_constant_l K (A:=P.w) iw
  have hr := (ok.real.2 h).mpr (fn0_function_l K hf)
  obtain ⟨v,vr,vt⟩ := real_pair Z ok ar br
  obtain ⟨u,ur,ut⟩ := real_pair Z ok hr vr
  obtain ⟨r,rr,rt⟩ := real_pair Z ok ok.right ur
  exact ⟨r,rr,h,hr,(cst _ _).mpr ⟨ok.zw,rfl⟩,u,ur,v,vr,rt,ut,vt⟩

theorem fork_inj (ok : P.Correct Z) {i j a b c d r : M.Domain} (ar : M.mem a P.reals)
    (br : M.mem b P.reals) (cr : M.mem c P.reals) (dr : M.mem d P.reals)
    (p : P.Fork r i a b) (q : P.Fork r j c d) : i=j ∧ a=c ∧ b=d := by
  obtain ⟨h,hr,ei,u,ur,v,vr,ru,hu,ab⟩ := p
  obtain ⟨h',hr',ej,u',ur',v',vr',ru',hu',cd⟩ := q
  obtain ⟨_,rfl⟩ := pair_inj Z ok ok.right ur ok.right ur' ru ru'
  obtain ⟨rfl,rfl⟩ := pair_inj Z ok hr vr hr' vr' hu hu'
  exact ⟨((ok.real.2 h).mp hr).1.2 _ _ _ ei ej,pair_inj Z ok ar br cr dr ab cd⟩

theorem no_leaf_fork (ok : P.Correct Z) {i a b s r : M.Domain} (sr : M.mem s P.reals)
    (p : P.Pair P.leaf s r) (q : P.Fork r i a b) : False := by
  obtain ⟨_,_,_,u,ur,_,_,ru,_⟩ := q
  exact ok.distinct (pair_inj Z ok ok.left sr ok.right ur p ru).1

theorem node_mono {E F l r y : M.Domain} (ef : M.MemberSubset E F) (p : P.Node E l r y) : P.Node F l r y := by
  obtain ⟨a,ar,t,te,ry,lt⟩ := p
  exact ⟨a,ar,t,ef t te,ry,lt⟩

theorem line_mono {E F l r y : M.Domain} (ef : M.MemberSubset E F) (p : P.Line E l r y) : P.Line F l r y := by
  rcases p with leaf|⟨i,iw,a,ar,b,br,code,x,xl,z,zl,d,dd,t,td,xn,zn,op⟩
  · exact .inl leaf
  · exact .inr ⟨i,iw,a,ar,b,br,code,x,xl,z,zl,d,dd,t,td,node_mono ef xn,node_mono ef zn,op⟩

end GhNormTermData
#print axioms GhNormTermData.fork_inj
#print axioms GhNormTermData.fork_code
end UltimateL.Intro.RankMarker
