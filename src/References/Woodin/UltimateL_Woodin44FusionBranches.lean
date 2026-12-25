import UltimateL_Woodin44FusionMaster

/-! Each actual subset of internal ω determines one exact master
branch. The upward closures are native set filters; all distinct
branches hit every enumerated genuine product dense set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCjMasterAt / ghCjMasterAt_m (G n x a) in M :=
  ⟪∃ f s, rd_entry0_sat_l(n,f,G) ∧ GhCjCut(n,x,s) ∧ rd_entry0_sat_l(s,a,f)⟫

set_predicate GhCjBranchFilter / ghCjBranchFilter_m (w P Q G x F) in M :=
  ⟪∀ p, p ∈ F ↔ p ∈ P ∧ ∃ n ∈ w, ∃ a ∈ P,
    GhCjMasterAt(G,n,x,a) ∧ rd_entry0_sat_l(a,p,Q)⟫

structure GhCjActualFilter (P Q F u : M.Domain) : Prop where
  sub : M.MemberSubset F P
  start : M.mem u F
  up : ∀ p q, M.mem p F → M.mem q P → Rd_entry_d p q Q → M.mem q F
  dir : ∀ p q, M.mem p F → M.mem q F → ∃ r, M.mem r F ∧
    Rd_entry_d r p Q ∧ Rd_entry_d r q Q

include Z in
theorem gh_cj_master_at_total {w P Q D E u G : M.Domain}
    (master : GhCjMaster (M:=M) w P Q D E u G) (x : M.Domain) :
    ∀ n, M.mem n w → ∃ a, M.mem a P ∧ GhCjMasterAt G n x a := by
  intro n nw
  obtain ⟨V,fn⟩ := master.fn
  obtain ⟨f,_,nf⟩ := fn.2.1 n nw
  obtain ⟨B,b,ff⟩ := master.stage n f nf
  obtain ⟨s,cut⟩ := gh_cj_cut_exists Z n x
  obtain ⟨a,ap,sa⟩ := ff.2.1 s ((b s).mpr (fun y ys => ((cut y).mp ys).1))
  exact ⟨a,ap,f,s,nf,cut,sa⟩

theorem gh_cj_master_at_bound {w P Q D E u G n x a : M.Domain}
    (master : GhCjMaster (M:=M) w P Q D E u G) (h : GhCjMasterAt G n x a) :
    M.mem n w ∧ M.mem a P := by
  obtain ⟨f,s,nf,cut,sa⟩ := h
  obtain ⟨V,gf⟩ := master.fn
  obtain ⟨B,b,ff⟩ := master.stage n f nf
  exact ⟨(gf.bound_l nf).1,(ff.bound_l sa).2⟩

include Z in
theorem gh_cj_master_at_unique {w P Q D E u G n x a b : M.Domain}
    (master : GhCjMaster (M:=M) w P Q D E u G)
    (h : GhCjMasterAt G n x a) (g : GhCjMasterAt G n x b) : a=b := by
  obtain ⟨f,s,nf,cut,sa⟩ := h
  obtain ⟨f',s',nf',cut',s'b⟩ := g
  obtain ⟨V,gf⟩ := master.fn
  obtain rfl := (fn0_function_l K gf).1.2 n f f' nf nf'
  obtain rfl := gh_cj_cut_unique Z cut cut'
  obtain ⟨B,_,ff⟩ := master.stage n f nf
  exact (fn0_function_l K ff).1.2 s a b sa s'b

include Z in
theorem gh_cj_master_at_initial {w P Q D E u G o x : M.Domain}
    (master : GhCjMaster (M:=M) w P Q D E u G) (ow : M.mem o w)
    (oz : ∀ v, ¬ M.mem v o) : GhCjMasterAt G o x u := by
  obtain ⟨V,gf⟩ := master.fn
  obtain ⟨f,_,nf⟩ := gf.2.1 o ow
  obtain ⟨s,cut⟩ := gh_cj_cut_exists Z o x
  exact ⟨f,s,nf,cut,master.initial o f s oz nf (fun v vs => ((cut v).mp vs).1)⟩

theorem gh_cj_master_at_step {w P Q D E u G n m x a b : M.Domain}
    (master : GhCjMaster (M:=M) w P Q D E u G) (mn : M.SuccessorOf m n)
    (h : GhCjMasterAt G n x a) (g : GhCjMasterAt G m x b) : Rd_entry_d b a Q := by
  obtain ⟨f,s,nf,cs,sa⟩ := h
  obtain ⟨f',t,mf',ct,tb⟩ := g
  have cut : GhCjCut n t s := by
    intro v
    refine (cs v).trans ⟨?_,?_⟩
    · rintro ⟨vn,vx⟩
      exact ⟨vn,(ct v).mpr ⟨(mn v).mpr (.inl vn),vx⟩⟩
    · rintro ⟨vn,vt⟩
      exact ⟨vn,((ct v).mp vt).2⟩
  exact (master.adjacent n m f f' mn nf mf').1 t b s a cut tb sa

include Z in
/-- Every branch has one actual native label-run set, and all later
labels strengthen earlier ones, including nonstandard ω. -/
theorem gh_cj_master_at_chain {w P Q D E u G : M.Domain}
    (hw : M.IsOmega w) (ord : Cond_order_d M P Q P)
    (master : GhCjMaster (M:=M) w P Q D E u G) (x : M.Domain) :
    ∃ f, Fn0_d w P f ∧ (∀ n a, Rd_entry_d n a f ↔ M.mem n w ∧ GhCjMasterAt G n x a) ∧
      ∀ n m a b, M.mem n m → GhCjMasterAt G n x a → GhCjMasterAt G m x b → Rd_entry_d b a Q := by
  obtainₛ (point) f,ff,read := ⟪n ∈ w ↦ a ∈ P | GhCjMasterAt(G,n,x,a)⟫ using J
  case value =>
    intro n nw
    obtain ⟨a,ap,ha⟩ := gh_cj_master_at_total Z master x n nw
    exact ⟨a,ap,ha,fun b hb => gh_cj_master_at_unique Z master ha hb⟩
  let φ : BinarySchema 1 := ⟨closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 1 := ⟨fun _ => Q,fun _ => Q⟩
  have sat a b : φ.denote ρ a b ↔ Rd_entry_d b a Q := by
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  have mono := ZF.rel_chain_l J Z φ ρ hw ff
    (fun a b c ap bp cp ab bc => (sat a c).mpr
      (ord.trans c b a cp bp ap ((sat b c).mp bc) ((sat a b).mp ab)))
    (fun n m a b mn na mb => (sat a b).mpr
      (gh_cj_master_at_step master mn ((read n a).mp na).2 ((read m b).mp mb).2))
  refine ⟨f,fn0_of_function_l K ff,read,fun n m a b nm na mb => ?_⟩
  exact (sat a b).mp (mono n m a b nm
    ((read n a).mpr ⟨(gh_cj_master_at_bound master na).1,na⟩)
    ((read m b).mpr ⟨(gh_cj_master_at_bound master mb).1,mb⟩))

include Z in
/-- The native upward closure of each master branch, with the same
specified initial true forcing condition. -/
theorem gh_cj_branch_filter {w P Q D E u G x F : M.Domain}
    (hw : M.IsOmega w) (uP : M.mem u P) (ord : Cond_order_d M P Q P)
    (master : GhCjMaster (M:=M) w P Q D E u G)
    (read : GhCjBranchFilter w P Q G x F) : GhCjActualFilter (M:=M) P Q F u := by
  obtain ⟨f,ff,law,mono⟩ := gh_cj_master_at_chain Z hw ord master x
  obtain ⟨o,oz,ow⟩ := hw.1.1
  refine ⟨fun p pf => ((read p).mp pf).1,?_,?_,?_⟩
  · exact (read u).mpr ⟨uP,o,ow,u,uP,gh_cj_master_at_initial Z master ow oz,ord.refl u uP⟩
  · intro p q pf qp pq
    obtain ⟨pp,n,nw,a,ap,ha,ap'⟩ := (read p).mp pf
    exact (read q).mpr ⟨qp,n,nw,a,ap,ha,ord.trans a p q ap pp qp ap' pq⟩
  · intro p q pf qf
    obtain ⟨pp,n,nw,a,ap,ha,ap'⟩ := (read p).mp pf
    obtain ⟨qp,m,mw,b,bp,hb,bq⟩ := (read q).mp qf
    have af := (read a).mpr ⟨ap,n,nw,a,ap,ha,ord.refl a ap⟩
    have bf := (read b).mpr ⟨bp,m,mw,b,bp,hb,ord.refl b bp⟩
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem mw) with eq|nm|mn
    · subst m
      obtain rfl := gh_cj_master_at_unique Z master ha hb
      exact ⟨a,af,ap',bq⟩
    · exact ⟨b,bf,ord.trans b a p bp ap pp (mono n m a b nm ha hb) ap',bq⟩
    · exact ⟨a,af,ap',ord.trans a b q ap bp qp (mono m n b a mn hb ha) bq⟩

/-- For distinct binary inputs, find one genuinely later level, past
both their first differing position and the dense set's index. -/
theorem gh_cj_branches_pair_hit {w P Q D E u G x y F H A U : M.Domain}
    (hw : M.IsOmega w) (prod : M.IsCartesianProduct J U P P)
    (sub : ∀ B, M.mem B D → M.MemberSubset B U)
    (inj : M.IsSetInjectionFromTo J E D w)
    (master : GhCjMaster (M:=M) w P Q D E u G)
    (xw : M.MemberSubset x w) (yw : M.MemberSubset y w) (ne : x≠y)
    (A_D : M.mem A D)
    (fx : GhCjBranchFilter w P Q G x F) (fy : GhCjBranchFilter w P Q G y H) :
    ∃ p c d, M.mem p A ∧ KPair_d M p c d ∧ M.mem c F ∧ M.mem d H := by
  have diff : ∃ i, M.mem i w ∧ ¬ (M.mem i x ↔ M.mem i y) := by
    apply Classical.byContradiction
    intro no
    apply ne
    exact Z.1.eq_of_same_members x y fun i => by
      by_cases iw : M.mem i w
      · exact Classical.byContradiction (fun h => no ⟨i,iw,h⟩)
      · exact iff_of_false (fun ix => iw (xw i ix)) (fun iy => iw (yw i iy))
  obtain ⟨i,iw,di⟩ := diff
  obtain ⟨j,jw,Aj⟩ := inj.1.2.2 A A_D
  obtain ⟨n,nw,inn,jn⟩ : ∃ n, M.mem n w ∧ M.mem i n ∧ M.mem j n := by
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem jw) with rfl|ij|ji
    · obtain ⟨n,ni,nw⟩ := hw.1.2 i iw
      exact ⟨n,nw,ni.predecessor_mem,ni.predecessor_mem⟩
    · obtain ⟨n,nj,nw⟩ := hw.1.2 j jw
      exact ⟨n,nw,(nj i).mpr (.inl ij),nj.predecessor_mem⟩
    · obtain ⟨n,ni,nw⟩ := hw.1.2 i iw
      exact ⟨n,nw,ni.predecessor_mem,(ni j).mpr (.inl ji)⟩
  obtain ⟨m,mw,mn⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ⟨i,inn⟩
  obtain ⟨V,gf⟩ := master.fn
  obtain ⟨f,_,mf⟩ := gf.2.1 m mw
  obtain ⟨g,_,ng⟩ := gf.2.1 n nw
  obtain ⟨s,sx⟩ := gh_cj_cut_exists Z n x
  obtain ⟨t,ty⟩ := gh_cj_cut_exists Z n y
  have sm : M.MemberSubset s n := fun v sv => ((sx v).mp sv).1
  have tm : M.MemberSubset t n := fun v tv => ((ty v).mp tv).1
  have st : s ≠ t := fun eq => di (by
    exact ⟨fun ix => ((ty i).mp (eq ▸ (sx i).mpr ⟨inn,ix⟩)).2,
      fun iy => ((sx i).mp (eq.symm ▸ (ty i).mpr ⟨inn,iy⟩)).2⟩)
  obtain ⟨k,b,kb,bst,hit⟩ := (master.adjacent m n f g mn mf ng).2 A A_D j jn Aj s t sm tm st
  obtain ⟨s',t',A',b',kb',bst',a,e,c,d,sa,te,p,pA,pcd,ac,ed⟩ := hit
  obtain ⟨rfl,rfl⟩ := J.injective kb kb'
  obtain ⟨rfl,rfl⟩ := J.injective bst bst'
  obtain ⟨c',cp,d',dp,pair⟩ := (prod p).mp (sub A A_D p pA)
  obtain ⟨rfl,rfl⟩ := J.injective pcd pair
  obtain ⟨B,bB,gg⟩ := master.stage n g ng
  exact ⟨p,c,d,pA,pcd,(fx c).mpr ⟨cp,n,nw,a,(gg.bound_l sa).2,⟨g,s,ng,sx,sa⟩,ac⟩,
    (fy d).mpr ⟨dp,n,nw,e,(gg.bound_l te).2,⟨g,t,ng,ty,te⟩,ed⟩⟩

#print axioms gh_cj_master_at_chain
#print axioms gh_cj_branch_filter
#print axioms gh_cj_branches_pair_hit
end UltimateL.Intro.RankMarker
