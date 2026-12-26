import UltimateL_WoodinHCChartMatrixTree
import UltimateL_WoodinGHMarkedCarrierReflection
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Cell / cell_m (f g q r j p) in M :=
  ⟪∃ u α, GhChartTapeRead(f,g,q,r,j,u) ∧ kpair0_sat_l(u,p,α)⟫

set_predicate Guard / guard_m (z f g d e q) in M :=
  ⟪(∀ j p v, Cell(f,g,q,z,j,p) → rd_entry0_sat_l(j,v,e) → rd_entry0_sat_l(p,v,g)) ∧
    (∀ n r i k j p h l v b, KP.succ0_sat_l(r,n) →
      rd_entry0_sat_l(n,i,f) → rd_entry0_sat_l(n,k,g) → GhChartTapeInput(q,i,k) →
      Cell(f,g,q,z,j,h) → Cell(f,g,q,r,j,p) →
      rd_entry0_sat_l(l,n,f) → rd_entry0_sat_l(l,j,g) → rd_entry0_sat_l(l,v,d) →
      rd_entry0_sat_l(h,b,f) → rd_entry0_sat_l(p,v,f) ∧ rd_entry0_sat_l(p,b,g))⟫

set_predicate AllRows / allRows_m (w Q T f g q) in M using I :=
  ⟪∀ r ∈ w, ∀ n ∈ w, ∀ s, Formula.satisfies_isFunctionFromTo_iff(s,n,Q) →
    (∀ k v, rd_entry0_sat_l(k,v,s) → GhChartTapeRead(f,g,q,r,k,v)) → s ∈ T⟫

theorem entry_mono {p q i v : M.Domain} (sub : M.MemberSubset p q)
    (iv : Rd_entry_d i v p) : Rd_entry_d i v q :=
  iv.elim fun z h => ⟨z,h.1,sub z h.2⟩

theorem tape_mono {f g p q r j v : M.Domain} (sub : M.MemberSubset p q)
    (h : GhChartTapeRead f g p r j v) : GhChartTapeRead f g q r j v := by
  obtain ⟨n,y,a,ny,nr,nj,ay⟩ := h
  exact ⟨n,y,a,entry_mono sub ny,nr,nj,ay⟩

theorem guard_mono {z f g d e p q : M.Domain} (sub : M.MemberSubset p q)
    (h : Guard z f g d e q) : Guard z f g d e p := by
  have cell {r j v} : Cell f g p r j v → Cell f g q r j v :=
    fun ⟨u,a,read,code⟩ => ⟨u,a,tape_mono sub read,code⟩
  constructor
  · intro j v b read; exact h.1 j v b (cell read)
  · rintro n r i k j v a l b t rn ni nk ⟨y,u,iy,yu⟩ ca cv
    exact h.2 n r i k j v a l b t rn ni nk ⟨y,u,entry_mono sub iy,yu⟩ (cell ca) (cell cv)

theorem column_tree {w Q T z f g d e G : M.Domain} :
    ∃ S, Tree_d (M := M) G S ∧ ∀ q,
      M.mem q S ↔ M.mem q G ∧ Guard z f g d e q ∧ AllRows Z w Q T f g q := by
  obtainₛ S,read := ⟪q ∈ G | Guard(z,f,g,d,e,q) ∧ AllRows(w,Q,T,f,g,q)⟫ using I
  refine ⟨S,⟨fun q h => ((read q).mp h).1,?_⟩,read⟩
  intro q h p pg sub
  obtain ⟨_,gd,all⟩ := (read q).mp h
  exact (read p).mpr ⟨pg,guard_mono sub gd,
    fun r rw n nw s sf tape => all r rw n nw s sf (fun k v kv => tape_mono sub (tape k v kv))⟩

theorem cell_support {f g q r j p : M.Domain} (h : Cell f g q r j p) :
    ∃ n v, Rd_entry_d n v q ∧ ∀ s, Rd_entry_d n v s → Cell f g s r j p := by
  obtain ⟨u,a,⟨n,v,b,nv,nr,nj,vc⟩,ua⟩ := h
  exact ⟨n,v,nv,fun _ nv' => ⟨u,a,⟨n,v,b,nv',nr,nj,vc⟩,ua⟩⟩

theorem cell_input_support {q i k : M.Domain} (h : GhChartTapeInput q i k) :
    ∃ v, Rd_entry_d i v q ∧ ∀ s, Rd_entry_d i v s → GhChartTapeInput s i k := by
  obtain ⟨v,u,iv,vu⟩ := h
  exact ⟨v,iv,fun _ iv' => ⟨v,u,iv',vu⟩⟩

theorem guard_branch {w A G S z f g d e q : M.Domain}
    (hw : M.IsOmega w) (gs : Fseq_space_d I w A G)
    (qf : M.IsSetFunctionFromTo I q w A) (qb : Branch_d G S q)
    (valid : ∀ s, M.mem s S → Guard z f g d e s) :
    Guard z f g d e q := by
  constructor
  · intro j p v h ev
    obtain ⟨n,y,ny,get⟩ := cell_support h
    obtain ⟨s,st,_,seen⟩ := branch_prefix_contains_reads Z hw gs qf qb [(n,y)] (by simpa using ny)
    exact (valid s st).1 j p v (get s (seen (n,y) (by simp))) ev
  · intro n r i k j p h l v b succ ni nk inp left right ln lj lv hb
    obtain ⟨u,iu,readI⟩ := cell_input_support inp
    obtain ⟨a,y,ay,readL⟩ := cell_support left
    obtain ⟨t,v',tv,readR⟩ := cell_support right
    let vals := [(i,u),(a,y),(t,v')]
    have reads : ∀ v ∈ vals, Rd_entry_d v.1 v.2 q := by
      intro v hv; simp [vals] at hv
      rcases hv with hv | hv | hv <;> subst v <;> assumption
    obtain ⟨s,st,_,seen⟩ := branch_prefix_contains_reads Z hw gs qf qb vals reads
    exact (valid s st).2 n r i k j p h l v b succ ni nk (readI s (seen (i,u) (by simp [vals])))
      (readL s (seen (a,y) (by simp [vals]))) (readR s (seen (t,v') (by simp [vals]))) ln lj lv hb

theorem row_branch {w Q T f g A F G S q r : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d I w f g) (rw : M.mem r w)
    (prod : M.IsCartesianProduct I A w Q) (fs : Fseq_space_d I w Q F)
    (gs : Fseq_space_d I w A G) (qf : M.IsSetFunctionFromTo I q w A)
    (qb : Branch_d G S q) (valid : ∀ s, M.mem s S → AllRows Z w Q T f g s) :
    ∃ b, M.IsSetFunctionFromTo I b w Q ∧ Branch_d F T b ∧
      ∀ k v, Rd_entry_d k v b ↔ M.mem k w ∧ GhChartTapeRead f g q r k v := by
  obtain ⟨b,bf,br⟩ := gh_chart_matrix_decode_row Z hw idx prod qf rw
  refine ⟨b,bf,?_,br⟩
  intro t tF tb
  obtain ⟨n,nw,tf⟩ := (fs t).mp tF
  obtain ⟨L,Lw,bound⟩ := gh_chart_row_addresses_bounded Z hw idx rw nw
  obtain ⟨s,sf,cut,_⟩ := ds_prefix_l I Z hw qf Lw
  have sq := (ds_restrict_iff_l I sf qf.1).mp cut
  apply valid s (qb s ((gs s).mpr ⟨L,Lw,sf⟩) sq) r rw n nw t tf
  intro k v kv
  obtain ⟨_,u,x,a,ux,ur,uk,xv⟩ := (br k v).mp (entry_mono tb kv)
  exact ⟨u,x,a,(cut.2 u x).mpr ⟨bound k (tf.input_mem_of_pairMember kv) u ur uk,ux⟩,ur,uk,xv⟩
#print axioms column_tree
#print axioms row_branch
#print axioms guard_branch
end UltimateL.RouteCol
