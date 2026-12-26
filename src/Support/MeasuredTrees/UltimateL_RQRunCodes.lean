import UltimateL_RQRealProjection

/-! # Real codes for weakly homogeneous trees

Code the measure at n+1 in digit n of the witness. The initial measure
is forced by the unique empty word. This one-place shift lets the graph
at length n see the measure on the n-th power, not just its predecessor.
-/
namespace UltimateL.Sealing.Measure.Word
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R A J P Q D U e x y r N n s μ ν : M.Domain}

set_predicate Records / records_m (w e y N) in M using Z.1 :=
  ⟪∀ i ∈ w, ∀ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) →
    ∀ μ, rd_entry0_sat_l(j,μ,N) → ∃ b, rd_entry0_sat_l(μ,b,e) ∧ rd_entry0_sat_l(i,b,y)⟫

set_predicate Run / run_m (w J P Q D U e r N) in M using Z.1, I :=
  ⟪∃ x y, Fn0_d(w,w,x) ∧ Fn0_d(w,w,y) ∧ Rp_d(J,x,y,r) ∧
    Fn0_d(w,U,N) ∧ Records(w,e,y,N) ∧ Rq_candidate_d(w,P,Q,D,x,N)⟫

set_predicate Threads / threads_m (w P N) in M :=
  ⟪∀ C B, Fn0_d(w,C,B) →
    (∀ i E, rd_entry0_sat_l(i,E,B) → ∃ μ, rd_entry0_sat_l(i,μ,N) ∧ E ∈ μ) →
    ∃ f, Fn0_d(w,P,f) ∧ ∀ i E, rd_entry0_sat_l(i,E,B) →
      ∃ p ∈ E, Fn0_d(i,P,p) ∧ p ⊆ f⟫

theorem record_tower (hw : M.IsOmega w) (num : M.IsSetInjectionFromTo I e U w)
    (fn : Fn0_d w U N) : ∃ y, Fn0_d w w y ∧ Records w e y N := by
  obtainₛ (point) y,fy,law := ⟪i ∈ w ↦ b ∈ w |
    ∃ j μ, Formula.satisfies_isSuccessor_iff(j,i) ∧ rd_entry0_sat_l(j,μ,N) ∧
      rd_entry0_sat_l(μ,b,e)⟫ using I
  case value =>
    intro i hi
    obtain ⟨j,succ,hj⟩ := hw.1.2 i hi
    obtain ⟨μ,hu,jm⟩ := fn.2.1 j hj
    obtain ⟨b,hb,mb⟩ := num.1.2.2 μ hu
    refine ⟨b,hb,⟨j,μ,succ,jm,mb⟩,?_⟩
    rintro b' ⟨j',ν,succ',jv,vb⟩
    obtain rfl := succ'.eq Z.1 succ
    obtain rfl := unique_edge fn jv jm
    exact num.1.1.2 _ _ _ mb vb
  refine ⟨y,fn0_of_function_l K fy,?_⟩
  intro i hi j _ succ μ jm
  obtain ⟨b,_,mb⟩ := num.1.2.2 μ (fn.bound_l jm).2
  exact ⟨b,mb,(law _ _).mpr ⟨hi,j,μ,succ,jm,mb⟩⟩

private theorem Run.row (pool : Rq_measure_pool_d w P U)
    (run : Run Z w J P Q D U e r N) (nm : Rd_entry_d n μ N) :
    ∃ X, Rq_words_d n P X ∧ FilterZF.Maximal_d (ℳ := M) X μ := by
  obtain ⟨_,_,_,_,_,fn,_,cand⟩ := run
  obtain ⟨X,ws,u,_⟩ := (cand.tower_l Z pool fn).measures n μ nm
  exact ⟨X,ws,u⟩

include Z in
private theorem zero_row {X : M.Domain} (empty : ∀ i, ¬ M.mem i n)
    (words : Rq_words_d n P X) (u : FilterZF.Maximal_d (ℳ := M) X μ) :
    ∀ E, M.mem E μ ↔ E = X := by
  intro E
  refine ⟨fun he => ?_,fun eq => eq.symm ▸ u.1.2.1⟩
  obtain ⟨v,hv⟩ := u.2.1 E he
  have only t (ht : M.mem t X) : t = n := by
    apply Z.1.eq_of_same_members
    intro p
    refine iff_of_false (fun hp => ?_) (empty p)
    obtain ⟨i,hi,_⟩ := ((words t).mp ht).1 p hp
    exact empty i hi
  exact Z.1.eq_of_same_members E X fun t =>
    ⟨u.1.1 E he t,fun ht => ((only v (u.1.1 E he v hv)).trans (only t ht).symm) ▸ hv⟩

private theorem digit_at
    (run : Run Z w J P Q D U e r N) (nm : Rd_entry_d n μ N)
    {i v : M.Domain} (iw : M.mem i w) (succ : M.SuccessorOf n i)
    (iv : Rd_entry_d i v r) :
    ∃ a b, Np_d I J a b v ∧ Rd_entry_d μ b e := by
  obtain ⟨x,y,_,fy,rp,fn,code,_⟩ := run
  obtain ⟨a,b,_,ib,ab⟩ := (rp.2 i v).mp iv
  obtain ⟨b',mb,ib'⟩ := code i iw n (fn.bound_l nm).1 succ μ nm
  obtain rfl := unique_edge fy ib' ib
  exact ⟨_,_,ab,mb⟩

/-- The central compatibility statement holds for all candidates, even
those rejected by the thread test. -/
theorem run_prefix_unique (hw : M.IsOmega w) (digits : Npair_d I w J)
    (num : M.IsSetInjectionFromTo I e U w) (pool : Rq_measure_pool_d w P U)
    {r' N' : M.Domain} (fs : Fn0_d n w s) (sr : M.MemberSubset s r) (sr' : M.MemberSubset s r')
    (run : Run Z w J P Q D U e r N) (run' : Run Z w J P Q D U e r' N')
    (nm : Rd_entry_d n μ N) (nv : Rd_entry_d n ν N') : μ = ν := by
  by_cases ne : ∃ i, M.mem i n
  · have ⟨_,_,_,_,_,fn,_⟩ := run
    obtain ⟨i,iw,succ⟩ := hw.exists_predecessor_of_mem_of_nonempty Z (fn.bound_l nm).1 ne
    obtain ⟨v,_,p,pr,hp⟩ := fs.2.1 i succ.predecessor_mem
    obtain ⟨a,b,ab,mb⟩ := digit_at Z run nm iw succ
      (show Rd_entry_d i v r from ⟨p,pr,sr p hp⟩)
    obtain ⟨c,d,cd,vd⟩ := digit_at Z run' nv iw succ
      (show Rd_entry_d i v r' from ⟨p,pr,sr' p hp⟩)
    exact num.2 μ ν b mb ((np_injective_l I digits ab cd).2.symm ▸ vd)
  · have empty i hi := ne ⟨i,hi⟩
    obtain ⟨X,wx,u⟩ := Run.row Z pool run nm
    obtain ⟨Y,wy,v⟩ := Run.row Z pool run' nv
    have eq := Z.1.eq_of_same_members X Y fun t => (wx t).trans (wy t).symm
    subst Y
    exact Z.1.eq_of_same_members μ ν fun E =>
      (zero_row Z empty wx u E).trans (zero_row Z empty wy v E).symm


variable {κ H G : M.Domain}

theorem run_graph (hw : M.IsOmega w) (digits : Npair_d I w J)
    (num : M.IsSetInjectionFromTo I e U w) (pool : Rq_measure_pool_d w P U)
    (Q D : M.Domain) :
    ∃ W H G, Fseq_space_d I w w W ∧ Tree_d W H ∧ Fn0_d H U G ∧
      (∀ s, M.mem s H ↔ M.mem s W ∧
        ∃ r N, Run Z w J P Q D U e r N ∧ M.MemberSubset s r) ∧
      ∀ r N, Run Z w J P Q D U e r N → ∀ n s μ,
        M.mem n w → Fn0_d n w s → M.MemberSubset s r →
        (Rd_entry_d s μ G ↔ Rd_entry_d n μ N) := by
  obtain ⟨W,ws⟩ := ZF.fseq_space_exists_l I Z hw w
  obtainₛ H,law := ⟪s ∈ W | ∃ r N, Run(w,J,P,Q,D,U,e,r,N) ∧ s ⊆ r⟫ using I
  have tree : Tree_d W H := by
    refine ⟨fun s hs => ((law s).mp hs).1,?_⟩
    intro t ht s sw st
    obtain ⟨_,r,N,a,tr⟩ := (law t).mp ht
    exact (law s).mpr ⟨sw,r,N,a,fun v hv => tr v (st v hv)⟩
  obtainₛ (point) G,fg,read := ⟪s ∈ H ↦ μ ∈ U |
    ∃ n r N, fn0_sat_l(n,w,s) ∧ Run(w,J,P,Q,D,U,e,r,N) ∧ s ⊆ r ∧
      rd_entry0_sat_l(n,μ,N)⟫ using I
  case value =>
    intro s hs
    obtain ⟨sw,r,N,a,sr⟩ := (law s).mp hs
    obtain ⟨n,nw,fs⟩ := (ws s).mp sw
    have f := fn0_of_function_l K fs
    have ⟨_,_,_,_,_,fn,_⟩ := a
    obtain ⟨μ,mu,nm⟩ := fn.2.1 n nw
    refine ⟨μ,mu,⟨n,r,N,f,a,sr,nm⟩,?_⟩
    rintro ν ⟨l,t,L,g,b,st,lv⟩
    obtain rfl := g.domain_eq_l Z.1 f
    exact run_prefix_unique Z hw digits num pool f sr st a b nm lv
  refine ⟨W,H,G,ws,tree,fn0_of_function_l K fg,law,?_⟩
  intro r N a n s μ nw fs sr
  have hs := (law s).mpr ⟨(ws s).mpr ⟨n,nw,fn0_function_l K fs⟩,r,N,a,sr⟩
  refine (read s μ).trans ⟨?_,fun nm => ⟨hs,n,r,N,fs,a,sr,nm⟩⟩
  rintro ⟨_,l,t,L,g,b,st,lm⟩
  obtain rfl := g.domain_eq_l Z.1 fs
  have ⟨_,_,_,_,_,fn,_⟩ := a
  obtain ⟨ν,_,nv⟩ := fn.2.1 _ nw
  exact (run_prefix_unique Z hw digits num pool fs sr st a b nv lm) ▸ nv

theorem run_projection (real : Baire_d I w R) (digits : Npair_d I w J)
    (num : M.IsSetInjectionFromTo I e U w)
    (measured : ∀ x, Fn0_d w w x → (M.mem x A ↔ Td_measured_projection_d w P Q D U x)) :
    ∃ B, M.MemberSubset B R ∧ RealProjection Z R J B A ∧
      ∀ r, M.mem r B ↔ M.mem r R ∧
        ∃ N, Run Z w J P Q D U e r N ∧ Rq_thread_complete_d w P N := by
  obtainₛ B,law := ⟪r ∈ R | ∃ N, Run(w,J,P,Q,D,U,e,r,N) ∧ Threads(w,P,N)⟫ using I
  refine ⟨B,fun r hr => ((law r).mp hr).1,?_,law⟩
  intro x hx
  have xx := (real.2 x).mp hx
  have fx := fn0_of_function_l K xx
  rw [measured x fx]
  constructor
  · rintro ⟨N,fn,sec,coh,threads⟩
    obtain ⟨y,fy,recog⟩ := record_tower Z real.1 num fn
    have yy := fn0_function_l K fy
    obtain ⟨r,fr,rp⟩ := rp_exists_l I Z digits xx yy
    exact ⟨y,r,(real.2 y).mpr yy,(law r).mpr ⟨(real.2 r).mpr fr,N,
      ⟨x,y,fx,fy,rp,fn,recog,fun i _ im => sec i (fn.bound_l im).1,coh⟩,threads⟩,rp⟩
  · rintro ⟨y,r,hy,hr,rp⟩
    obtain ⟨_,N,⟨x',y',fx',fy',rp',fn,_,cand⟩,threads⟩ := (law r).mp hr
    obtain ⟨rfl,rfl⟩ := rp_injective_l I Z.1 digits xx ((real.2 y).mp hy)
      (fn0_function_l K fx') (fn0_function_l K fy') rp rp'
    refine ⟨N,fn,?_,cand.2,threads⟩
    intro n nw
    obtain ⟨μ,_,nm⟩ := fn.2.1 n nw
    exact cand.1 n μ nm


variable {W : M.Domain}

private theorem read_branch (hw : M.IsOmega w)
    (words : Fseq_space_d I w w W) (fg : Fn0_d H U G)
    (fr : M.IsSetFunctionFromTo I r w w) (branch : Branch_d W H r) :
    ∃ N, Fn0_d w U N ∧ ∀ n s μ, M.mem n w → Fn0_d n w s → M.MemberSubset s r →
      (Rd_entry_d s μ G ↔ Rd_entry_d n μ N) := by
  obtainₛ (point) N,fn,law := ⟪n ∈ w ↦ μ ∈ U |
    ∃ s, Fn0_d(n,w,s) ∧ s ⊆ r ∧ rd_entry0_sat_l(s,μ,G)⟫ using I
  case value =>
    intro n nw
    obtain ⟨s,f,cut,_⟩ := ds_prefix_l I Z hw fr nw
    have sr := (ds_restrict_iff_l I f fr.1).mp cut
    obtain ⟨μ,mu,sm⟩ := fg.2.1 s (branch _ ((words s).mpr ⟨n,nw,f⟩) sr)
    refine ⟨μ,mu,⟨s,fn0_of_function_l K f,sr,sm⟩,?_⟩
    rintro ν ⟨t,ft,tr,tv⟩
    obtain rfl := ((ds_restrict_iff_l I (fn0_function_l K ft) fr.1).mpr tr).eq Z.1 cut
    exact unique_edge fg sm tv
  refine ⟨N,fn0_of_function_l K fn,?_⟩
  intro n s μ nw fs sr
  refine Iff.trans ?_ (law n μ).symm
  refine ⟨fun sm => ⟨nw,s,fs,sr,sm⟩,?_⟩
  rintro ⟨_,t,ft,tr,tm⟩
  have eq := ((ds_restrict_iff_l I (fn0_function_l K ft) fr.1).mpr tr).eq Z.1
    ((ds_restrict_iff_l I (fn0_function_l K fs) fr.1).mpr sr)
  exact eq ▸ tm

/-- No spurious candidate appears at a limit. For a prefix of length
n, one approximating run already agrees on every row up to and
including n, as well as the first n digits of both coordinates. -/
theorem run_closed (hw : M.IsOmega w) (digits : Npair_d I w J)
    (words : Fseq_space_d I w w W) (fg : Fn0_d H U G)
    (nodes : ∀ s, M.mem s H ↔ M.mem s W ∧
      ∃ r N, Run Z w J P Q D U e r N ∧ M.MemberSubset s r)
    (read : ∀ r N, Run Z w J P Q D U e r N → ∀ n s μ,
      M.mem n w → Fn0_d n w s → M.MemberSubset s r →
      (Rd_entry_d s μ G ↔ Rd_entry_d n μ N))
    (fr : M.IsSetFunctionFromTo I r w w) (branch : Branch_d W H r) :
    ∃ N, Run Z w J P Q D U e r N := by
  obtain ⟨N,fn,law⟩ := read_branch Z hw words fg fr branch
  obtain ⟨x,y,fx,fy,rp⟩ := rp_decode_l I Z digits fr
  have approx (n : M.Domain) (nw : M.mem n w) :
      ∃ x' y' N', Records w e y' N' ∧ Rq_candidate_d w P Q D x' N' ∧ Fn0_d w U N' ∧
        (∀ k μ, M.MemberSubset k n → Rd_entry_d k μ N → Rd_entry_d k μ N') ∧
        (∀ a, Fn0_d n w a → M.MemberSubset a x' → M.MemberSubset a x) ∧
        (∀ i b, M.mem i n → Rd_entry_d i b y' → Rd_entry_d i b y) := by
    obtain ⟨a,fa,ca,_⟩ := ds_prefix_l I Z hw fx nw
    obtain ⟨b,fb,cb,_⟩ := ds_prefix_l I Z hw fy nw
    obtain ⟨s,fs,ab⟩ := rp_exists_l I Z digits fa fb
    have sr := (rp_subset_l I digits fa fb ab rp).mpr
      ⟨(ds_restrict_iff_l I fa fx.1).mp ca,(ds_restrict_iff_l I fb fy.1).mp cb⟩
    obtain ⟨_,t,L,run,st⟩ := (nodes s).mp (branch s ((words s).mpr ⟨n,nw,fs⟩) sr)
    have ⟨x',y',fx',fy',rp',fl,recog,cand⟩ := run
    obtain ⟨ax,by₀⟩ := (rp_subset_l I digits fa fb ab rp').mp st
    have cx := (ds_restrict_iff_l I fa (fn0_function_l K fx').1).mpr ax
    have cy' := (ds_restrict_iff_l I fb (fn0_function_l K fy').1).mpr by₀
    refine ⟨x',y',L,recog,cand,fl,?_,?_,?_⟩
    · intro k μ kn km
      have kw := (fn.bound_l km).1
      obtain ⟨p,fp,cut,_⟩ := ds_prefix_l I Z hw fr kw
      have pr := (ds_restrict_iff_l I fp fr.1).mp cut
      have ps := ds_prefix_mono_l I fp fs.1 cut ((ds_restrict_iff_l I fs fr.1).mpr sr) kn
      have f := fn0_of_function_l K fp
      exact (read t L run k p μ kw f (fun z hz => st z (ps z hz))).mp
        ((law k p μ kw f pr).mpr km)
    · intro u fu ux
      have eq := ((ds_restrict_iff_l I (fn0_function_l K fu)
        (fn0_function_l K fx').1).mpr ux).eq Z.1 cx
      exact eq.symm ▸ (ds_restrict_iff_l I fa fx.1).mp ca
    · intro i d hi id'
      exact ((cb.2 i d).mp ((cy'.2 i d).mpr ⟨hi,id'⟩)).2
  refine ⟨N,x,y,fn0_of_function_l K fx,fn0_of_function_l K fy,rp,fn,?_,?_,?_⟩
  · intro i iw n nw succ μ nm
    obtain ⟨_,_,_,recog,_,_,same,_,sy⟩ := approx n nw
    obtain ⟨b,mb,ib⟩ := recog i iw n nw succ μ (same _ _ (fun _ h => h) nm)
    exact ⟨b,mb,sy _ _ succ.predecessor_mem ib⟩
  · intro n μ nm
    obtain ⟨_,_,_,_,cand,fl,same,sx,_⟩ := approx n (fn.bound_l nm).1
    have nm' := same _ _ (fun _ h => h) nm
    obtain ⟨E,ν,X,a,nv,ev,ws,fa,ax,sec⟩ := cand.1 n μ nm'
    obtain rfl := unique_edge fl nv nm'
    exact ⟨E,_,X,a,nm,ev,ws,fa,sx _ fa ax,sec⟩
  · intro n m μ ν nm mv sub
    obtain ⟨_,_,_,_,cand,_,same,_⟩ := approx m (fn.bound_l mv).1
    exact cand.2 n m μ ν (same _ _ sub nm) (same _ _ (fun _ h => h) mv) sub


/-- A single internal system on a (possibly proper) tree of paired words.
Off the tree the relation is false. On every branch, even a rejected
one, the graph determines a coherent tower. -/
def HomogeneousOnTree (Z : M.Models ZF) (w R B κ : M.Domain) : Prop :=
  ∃ P W H U G, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w W ∧ Tree_d W H ∧ Fn0_d H U G ∧
    (∀ n s μ, M.mem n w → Fn0_d n w s → Rd_entry_d s μ G →
      ∃ X, Rq_words_d n P X ∧ FilterZF.Maximal_d (ℳ := M) X μ ∧ Ed_complete_d κ X μ) ∧
    ∀ r, M.mem r R → (M.mem r B → Branch_d W H r) ∧
      (Branch_d W H r → ∃ N, Fn0_d w U N ∧
        (∀ n s μ, M.mem n w → Fn0_d n w s → M.MemberSubset s r →
          (Rd_entry_d s μ G ↔ Rd_entry_d n μ N)) ∧
        Td_coherent_tower_d P N ∧ (M.mem r B ↔ Rq_thread_complete_d w P N))

theorem weak_of_pool (real : Baire_d I w R) (digits : Npair_d I w J)
    (wk : M.mem w κ) (count : M.CardinalLessOrEqual I U w)
    (closed : Rq_complete_pool_d w P κ U)
    (measured : ∀ x, Fn0_d w w x → (M.mem x A ↔ Td_measured_projection_d w P Q D U x)) :
    ∃ B, M.MemberSubset B R ∧ RealProjection Z R J B A ∧ HomogeneousOnTree Z w R B κ := by
  obtain ⟨e,num⟩ := count
  have pool := closed.countably_complete_l wk
  obtain ⟨B,sub,pr,mem⟩ := run_projection Z real digits num measured
  obtain ⟨W,H,G,ws,tree,fg,nodes,read⟩ := run_graph Z real.1 digits num pool Q D
  refine ⟨B,sub,pr,P,W,H,U,G,ws,tree,fg,?_,?_⟩
  · intro n s μ nw fs sm
    obtain ⟨_,r,N,a,sr⟩ := (nodes s).mp (fg.bound_l sm).1
    have nm := (read r N a n s μ nw fs sr).mp sm
    obtain ⟨X,x,u⟩ := Run.row Z pool a nm
    obtain ⟨_,Y,_,y,v,c⟩ := closed μ (fg.bound_l sm).2
    have eq := Z.1.eq_of_same_members Y X fun t => ⟨u.1.1 Y v.1.2.1 t,
      v.1.1 X u.1.2.1 t⟩
    exact ⟨X,x,u,eq ▸ c⟩
  intro r hr
  constructor
  · intro rb s sw sr
    obtain ⟨_,N,a,_⟩ := (mem r).mp rb
    exact (nodes s).mpr ⟨sw,r,N,a,sr⟩
  intro branch
  have fr := (real.2 r).mp hr
  obtain ⟨N,a⟩ := run_closed Z real.1 digits ws fg nodes read fr branch
  have ⟨_,_,_,_,_,fn,_,cand⟩ := a
  refine ⟨N,fn,read r N a,cand.2,?_,fun good => (mem r).mpr ⟨hr,N,a,good⟩⟩
  intro rb
  obtain ⟨_,L,b,complete⟩ := (mem r).mp rb
  have ⟨_,_,_,_,_,fl,_⟩ := b
  have eq : L = N := by
    apply Fn0_d.ext_l Z.1 fl fn
    intro n nw
    obtain ⟨s,f,cut,_⟩ := ds_prefix_l I Z real.1 fr nw
    have fs := fn0_of_function_l K f
    have sr := (ds_restrict_iff_l I f fr.1).mp cut
    obtain ⟨μ,_,lm⟩ := fl.2.1 n nw
    exact ⟨μ,lm,(read _ _ a n s μ nw fs sr).mp ((read _ _ b n s μ nw fs sr).mpr lm)⟩
  exact eq ▸ complete

end UltimateL.Sealing.Measure.Word
