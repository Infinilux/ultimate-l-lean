import UltimateL_WoodinGHNormIntrinsicChartTest
import UltimateL_WoodinGHNormRankComparison

/-! The comparison certificate uses the actual ordinal values of
all named charts decoded from the fixed main certificate. The real code
for a lane is part of a node label, not part of the ordinal value. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {k : Nat} (data : Rt_form_m (k+2))

noncomputable def ghNormJDataRead_m {n} (e : Fin k → Term n) (H R u p : Term n) : Formula 1 n :=
  rt_lower_m data H R (Fin.cases u (Fin.cases p e))

@[local simp] theorem ghNormJDataRead_m_freeClosed {n} (e : Fin k → Term n) (H R u p : Term n)
    (he : ∀ i, (e i).freeSupport = []) (hh : H.freeSupport = []) (hr : R.freeSupport = [])
    (hu : u.freeSupport = []) (hp : p.freeSupport = []) :
    (ghNormJDataRead_m data e H R u p).FreeClosed :=
  rt_lower_closed_l data H R _ hh hr (Fin.cases hu (Fin.cases hp he))

def GhNormJDataRead (e : Env M k) (H R u p : M.Domain) : Prop :=
  Rt_truth_d H R data (Fin.cases u (Fin.cases p e.bound))

theorem ghNormJDataRead_sat_l (ext : Extensional M) {n} (ρ : Env M n)
    (e : Fin k → Term n) (H R u p : Term n) :
    Formula.satisfies ρ (ghNormJDataRead_m data e H R u p) ↔
      GhNormJDataRead data ⟨fun i => (e i).eval ρ,ρ.free⟩ (H.eval ρ) (R.eval ρ) (u.eval ρ) (p.eval ρ) := by
  exact (rt_lower_sat_l ext data ρ H R _).trans
    (Iff.of_eq (congrArg (Rt_truth_d (H.eval ρ) (R.eval ρ) data)
      (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))

/-- The actual place of the outer oracle in the rank decoder. -/
noncomputable def ghNormJDataSchema : BinarySchema (k+2) :=
  ⟨closedₛ ghNormJDataRead_m data (fun i => .bound ⟨i.val+4,by omega⟩)
    (.bound 2) (.bound 3) (.bound 1) .newest⟩

include Z in
theorem gh_norm_j_data_schema (e : Env M k) (H R u p : M.Domain) :
    (ghNormJDataSchema data).denote ((e.push R).push H) u p ↔
    GhNormJDataRead data e H R u p := by
  simp only [ghNormJDataSchema,schema_eval]
  exact ghNormJDataRead_sat_l data Z.1 _ _ _ _ _ _

variable {n : Nat} (key : BinarySchema n)
set_predicate GhNormJData / ghNormJData_m (e:assign[n] R p L) in M using key :=
  ⟪L ⊆ R ∧ ∀ u ∈ R, u ∈ L ↔ binary_pred_sat_l(e,u,p)⟫

set_predicate GhNormJValue / ghNormJValue_m (e:assign[n] w R f g c i) in M using Z, J, K, Z.1, key :=
  ⟪KP.ord0_sat_l(i) ∧ ∃ p ∈ R, ∃ a ∈ R, GhCodePair(w,f,g,p,a,c) ∧
    ∃ L T G, GhNormJData(e,R,p,L) ∧ GhNormChartBase(w,R,f,g,T,L,G) ∧ rd_entry0_sat_l(a,i,G)⟫

set_predicate GhNormJPred / ghNormJPred_m (e:assign[n] w R f g c d) in M using key :=
  ⟪∃ p ∈ R, ∃ a ∈ R, ∃ b ∈ R, ∃ ab ∈ R,
    GhCodePair(w,f,g,p,a,c) ∧ GhCodePair(w,f,g,p,b,d) ∧ GhCodePair(w,f,g,a,b,ab) ∧
    binary_pred_sat_l(e,ab,p)⟫

private set_predicate GhNormJValueSingleton / ghNormJValueSingleton_m (e:assign[n] w R f g c s) in M using Z, J, K, Z.1, key :=
  ⟪∃ i, GhNormJValue(e,w,R,f,g,c,i) ∧ ∀ m, m ∈ s ↔ GhEqual(m,i)⟫

variable {w R f g : M.Domain} {e : Env M n}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
local_alias "rf" => fun u (ur : M.mem u R) => fn0_of_function_l K ((real.2 u).mp ur)

include Z in
theorem gh_norm_j_data_exists (e : Env M n) (R p : M.Domain) :
    ∃ L, GhNormJData key e R p L := by
  obtainₛ L,l := ⟪u ∈ R | binary_pred_sat_l[key] (e,u,p)⟫
  exact ⟨L,fun u hu => ((l u).mp hu).1,fun u ur => (l u).trans (and_iff_right ur)⟩

include Z in
theorem gh_norm_j_data_unique {p L L' : M.Domain}
    (a : GhNormJData key e R p L) (b : GhNormJData key e R p L') : L=L' := by
  apply Z.1.eq_of_same_members
  intro u
  exact ⟨fun h => (b.2 u (a.1 u h)).mpr ((a.2 u (a.1 u h)).mp h),
    fun h => (a.2 u (b.1 u h)).mpr ((b.2 u (b.1 u h)).mp h)⟩

include Z in
theorem gh_norm_j_chart_map_unique {L T T' G G' : M.Domain}
    (a : GhNormChartBase (M:=M) w R f g T L G) (b : GhNormChartBase (M:=M) w R f g T' L G') :
    G = G' := by
  obtain ⟨_,_,Q,qa,ar,_,_⟩ := a
  obtain ⟨_,_,P,pb,br,_,_⟩ := b
  have eq : Wc_map_d R Q T' G' := by
    refine ⟨pb.transitive,pb.function,pb.onto,?_⟩
    intro a ar' v vt av u ut
    refine (pb.equation a ar' v vt av u ut).trans ?_
    exact exists_congr fun d => and_congr_right fun _ =>
      and_congr ((br d a).trans (ar d a).symm) Iff.rfl
  exact Wc_map_d.graph_unique_l Z qa eq

include real idx in
theorem gh_norm_j_value_unique {c i j : M.Domain}
    (a : GhNormJValue key e w R f g c i) (b : GhNormJValue key e w R f g c j) :
    i = j := by
  obtain ⟨_,p,pr,a,ar,cp,L,T,G,ad,chartA,ai⟩ := a
  obtain ⟨_,q,qr,b,br,dq,L',T',G',bd,bt,bj⟩ := b
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf p pr) (rf a ar) (rf q qr) (rf b br) cp dq
  obtain rfl := gh_norm_j_data_unique Z key ad bd
  obtain rfl := gh_norm_j_chart_map_unique Z chartA bt
  obtain ⟨_,_,_,wc,_,_,_⟩ := chartA
  exact (fn0_function_l K wc.function).1.2 _ _ _ ai bj

include real idx in
theorem gh_norm_j_predecessor_cover {d j : M.Domain}
    (val : GhNormJValue key e w R f g d j) {i : M.Domain} (lt : M.mem i j) :
    ∃ c, M.mem c R ∧ GhNormJValue key e w R f g c i ∧ GhNormJPred key e w R f g c d := by
  obtain ⟨oj,p,pr,b,br,dp,L,T,G,rd,chart,bj⟩ := val
  have full := chart
  obtain ⟨_,tr,Q,wc,read,edge,_⟩ := chart
  obtain ⟨a,ar,ai⟩ := wc.onto i (tr j (wc.function.bound_l bj).2 i lt)
  obtain ⟨c,cp⟩ := gh_codePair_exists Z real.1 idx (rf p pr) (rf a ar)
  obtain ⟨ab,abp⟩ := gh_codePair_exists Z real.1 idx (rf a ar) (rf b br)
  have abr := (real.2 ab).mpr (fn0_function_l K abp.1)
  have qp := (read a b).mp ((edge a b i j ai bj).mpr lt)
  obtain ⟨_,_,ab',abp',h⟩ := qp
  obtain rfl := gh_pair_unique Z idx (rf a ar) (rf b br) abp abp'
  exact ⟨c,(real.2 c).mpr (fn0_function_l K cp.1),
    ⟨oj.mem lt,p,pr,a,ar,cp,L,T,G,rd,full,ai⟩,
    ⟨p,pr,a,ar,b,br,ab,abr,cp,dp,abp,(rd.2 ab abr).mp h⟩⟩

include real idx in
theorem gh_norm_j_predecessor_decreases {c d i j : M.Domain}
    (a : GhNormJValue key e w R f g c i) (b : GhNormJValue key e w R f g d j)
    (pred : GhNormJPred key e w R f g c d) : M.mem i j := by
  obtain ⟨_,p,pr,a,ar,cp,L,T,G,ad,chartA,ai⟩ := a
  obtain ⟨_,q,qr,b,br,dq,L',T',G',bd,bt,bj⟩ := b
  obtain ⟨s,sr,u,ur,v,vr,ab,abr,cu,dv,abp,r⟩ := pred
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf p pr) (rf a ar) (rf s sr) (rf u ur) cp cu
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf q qr) (rf b br) (rf p pr) (rf v vr) dq dv
  obtain rfl := gh_norm_j_data_unique Z key ad bd
  obtain rfl := gh_norm_j_chart_map_unique Z chartA bt
  obtain ⟨_,_,_,_,read,edge,_⟩ := chartA
  exact (edge _ _ _ _ ai bj).mp ((read _ _).mpr ⟨ar,br,ab,abp,(ad.2 ab abr).mpr r⟩)

set_option maxHeartbeats 2400000
include real idx in
/-- Every ordinal already named in a genuine raw lane is included in
a single actual ordinal-bounded graph. No choice of individual charts
is necessary, and failing main candidates cannot make a false rank. -/
theorem gh_norm_j_rank_graph :
    ∃ X δ F P, M.MemberSubset X R ∧ GhNormActualRank (M:=M) X δ F P ∧
      (∀ c, M.mem c X ↔ M.mem c R ∧ ∃ i, GhNormJValue key e w R f g c i) ∧
      (∀ c i, Rd_entry_d c i F ↔ M.mem c X ∧ GhNormJValue key e w R f g c i) ∧
      ∀ c d, Rd_entry_d c d P ↔ M.mem c X ∧ M.mem d X ∧ GhNormJPred key e w R f g c d := by
  obtainₛ X,xread := ⟪c ∈ R | ∃ i, GhNormJValue[key] (e,w,R,f,g,c,i)⟫
  let ρ : Env M (n+4) := (((e.push g).push f).push R).push w
  let φ : BinarySchema (n+4) := ⟨closedₛ ghNormJValueSingleton_m key
    (fun i => .bound ⟨i.val+6,by omega⟩) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 1) .newest⟩
  have sat c s : φ.denote ρ c s ↔ GhNormJValueSingleton key e w R f g c s := by
    simp only [φ,schema_eval]
    exact ghNormJValueSingleton_sat_l Z key _ _ _ _ _ _ _ _
  have total c (cx : M.mem c X) : ∃ s, φ.denote ρ c s := by
    obtain ⟨_,i,ci⟩ := (xread c).mp cx
    obtainₛ s,sing := ⟪{i}⟫
    exact ⟨s,(sat c s).mpr ⟨i,ci,sing⟩⟩
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ X total
  obtain ⟨δ,ord,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) B
  obtainₛ (point) F,fn,read := ⟪c ∈ X ↦ i ∈ δ | GhNormJValue[key] (e,w,R,f,g,c,i)⟫ using J
  case unique =>
    intro c _ i j ci cj
    exact gh_norm_j_value_unique Z key real idx ci cj
  case bound =>
    intro c i cx ci
    obtain ⟨s,sB,cs⟩ := collect c cx
    obtain ⟨j,cj,sing⟩ := (sat c s).mp cs
    obtain rfl := gh_norm_j_value_unique Z key real idx ci cj
    exact bound s sB i ((sing i).mpr rfl) ci.1
  obtainₛ P,_pr,pread := ⟪c,d ∈ X | GhNormJPred[key] (e,w,R,f,g,c,d)⟫ using J
  refine ⟨X,δ,F,P,fun c cx => ((xread c).mp cx).1,⟨ord,fn0_of_function_l K fn,?_,?_⟩,xread,read,pread⟩
  · intro d j dj i lt
    obtain ⟨dX,dj⟩ := (read d j).mp dj
    obtain ⟨c,cr,ci,cd⟩ := gh_norm_j_predecessor_cover Z key real idx dj lt
    have cx := (xread c).mpr ⟨cr,i,ci⟩
    exact ⟨c,(read c i).mpr ⟨cx,ci⟩,(pread c d).mpr ⟨cx,dX,cd⟩⟩
  · intro c d i j ci dj cd
    exact gh_norm_j_predecessor_decreases Z key real idx ((read c i).mp ci).2 ((read d j).mp dj).2 ((pread c d).mp cd).2.2


/-- A single real pair codes one comparison of two lane/name nodes. -/
set_predicate GhNormJHit / ghNormJHit_m (w f g Q c d) in M :=
  ⟪∃ u ∈ Q, GhCodePair(w,f,g,c,d,u)⟫

def GhNormJCheck (e : Env M n) (w R f g Q : M.Domain) : Prop :=
  ∀ c d, M.mem c R → M.mem d R →
    (∃ i, GhNormJValue key e w R f g c i) →
    (∃ j, GhNormJValue key e w R f g d j) →
      (GhNormJHit w f g Q c d ↔ ∃ a, M.mem a R ∧
        (∃ i, GhNormJValue key e w R f g a i) ∧
        GhNormJPred key e w R f g a d ∧ ¬ GhNormJHit w f g Q a c)

include real idx in
theorem gh_norm_j_checked_comparison {Q : M.Domain}
    (ck : GhNormJCheck key e w R f g Q) {c d i j : M.Domain}
    (cr : M.mem c R) (dr : M.mem d R)
    (ci : GhNormJValue key e w R f g c i) (dj : GhNormJValue key e w R f g d j) :
    GhNormJHit w f g Q c d ↔ M.mem i j := by
  obtain ⟨X,δ,F,P,xr,rk,xread,fread,pread⟩ := gh_norm_j_rank_graph Z key real idx (e:=e)
  obtainₛ A,_aRel,ar := ⟪u,v ∈ X | GhNormJHit(w,f,g,Q,u,v)⟫ using J
  have rcheck : GhNormRankRecursor (M:=M) X P A := by
    intro u ux v vx
    obtain ⟨ur,hu⟩ := (xread u).mp ux
    obtain ⟨vr,hv⟩ := (xread v).mp vx
    refine ((ar u v).trans (and_iff_right ux)).trans ?_
    refine (and_iff_right vx).trans ((ck u v ur vr hu hv).trans ?_)
    refine exists_congr fun a => ?_
    constructor
    · rintro ⟨ar',ha,p,nh⟩
      have ax := (xread a).mpr ⟨ar',ha⟩
      exact ⟨ax,(pread a v).mpr ⟨ax,vx,p⟩,fun h => nh ((ar a u).mp h).2.2⟩
    · rintro ⟨ax,p,n⟩
      obtain ⟨ar',ha⟩ := (xread a).mp ax
      exact ⟨ar',ha,((pread a v).mp p).2.2,fun h => n ((ar a u).mpr ⟨ax,ux,h⟩)⟩
  have cx := (xread c).mpr ⟨cr,i,ci⟩
  have dx := (xread d).mpr ⟨dr,j,dj⟩
  exact ((ar c d).trans (and_iff_right cx) |>.trans (and_iff_right dx)).symm.trans
    (gh_norm_rank_recursor_correct Z rk rcheck c d i j ((fread c i).mpr ⟨cx,ci⟩)
      ((fread d j).mpr ⟨dx,dj⟩))

include real idx in
/-- An inhabited diagram of all comparisons, packaged as a single
auxiliary set of reals. The certificate is not minimized with H. -/
theorem gh_norm_j_exists :
    ∃ Q, M.MemberSubset Q R ∧ GhNormJCheck key e w R f g Q := by
  obtain ⟨X,δ,F,P,xr,rk,xread,fread,pread⟩ := gh_norm_j_rank_graph Z key real idx (e:=e)
  obtain ⟨A,rcheck,_⟩ := gh_norm_rank_recursor_exists Z rk
  obtainₛ Q,pack := ⟪u ∈ R | ∃ c ∈ X, ∃ d ∈ X,
    GhCodePair(w,f,g,c,d,u) ∧ rd_entry0_sat_l(c,d,A)⟫
  have hit c d (cx : M.mem c X) (dx : M.mem d X) :
      GhNormJHit w f g Q c d ↔ Rd_entry_d c d A := by
    constructor
    · rintro ⟨u,uq,pair⟩
      obtain ⟨_,c',cx',d',dx',pair',a⟩ := (pack u).mp uq
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf _ (xr _ cx)) (rf _ (xr _ dx))
        (rf _ (xr _ cx')) (rf _ (xr _ dx')) pair pair'
      exact a
    · intro a
      obtain ⟨u,p⟩ := gh_codePair_exists Z real.1 idx (rf _ (xr _ cx)) (rf _ (xr _ dx))
      exact ⟨u,(pack u).mpr ⟨(real.2 u).mpr (fn0_function_l K p.1),c,cx,d,dx,p,a⟩,p⟩
  refine ⟨Q,fun u h => ((pack u).mp h).1,?_⟩
  intro c d cr dr hc hd
  have cx := (xread c).mpr ⟨cr,hc⟩
  have dx := (xread d).mpr ⟨dr,hd⟩
  refine (hit c d cx dx).trans ((rcheck c cx d dx).trans ?_)
  refine exists_congr fun a => ?_
  constructor
  · rintro ⟨ax,p,n⟩
    obtain ⟨ar,ha⟩ := (xread a).mp ax
    exact ⟨ar,ha,((pread a d).mp p).2.2,fun h => n ((hit a c ax cx).mp h)⟩
  · rintro ⟨ar,ha,p,n⟩
    have ax := (xread a).mpr ⟨ar,ha⟩
    exact ⟨ax,(pread a d).mpr ⟨ax,dx,p⟩,fun h => n ((hit a c ax cx).mpr h)⟩

#print axioms gh_norm_j_checked_comparison
#print axioms gh_norm_j_exists

#print axioms gh_norm_j_rank_graph
end UltimateL.Intro.RankMarker
