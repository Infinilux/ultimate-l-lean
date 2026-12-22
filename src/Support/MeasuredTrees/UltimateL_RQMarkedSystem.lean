import UltimateL_RQWordSystem
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedThreadBad
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTagPool

/-! # From the seed measures on marked histories to a homogeneous system

The marked tree can be read by a length preserving code on finite words.
We use its actual pool, including the principal row at length zero.
All thread tests below are internal sets.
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
variable {w κ o L Y J P γ S F U₀ U H h N : M.Domain}
    (pool : Td_measure_pool_d Z w κ o L Y J P γ S F U₀ U)
    (empty : ∀ x, ¬ M.mem x o)

include pool empty in
private theorem marked_project {n m s t μ ν : M.Domain}
    (fs : Fn0_d n Y s) (ft : Fn0_d m Y t) (st : M.MemberSubset s t)
    (a : Td_tag_source_d o F U₀ n s μ) (b : Td_tag_source_d o F U₀ m t ν) :
    ∃ X X', Rq_words_d n P X ∧ Rq_words_d m P X' ∧
      ∀ D, M.MemberSubset D X → ∃ E,
        (∀ y, M.mem y E ↔ M.mem y X' ∧ ∃ r, M.mem r D ∧ M.MemberSubset r y) ∧
        (M.mem D μ ↔ M.mem E ν) := by
  obtain ⟨X,x,u,_⟩ := pool.source_l Z fs a
  obtain ⟨Y',y,v,_⟩ := pool.source_l Z ft b
  refine ⟨X,Y',fun z => (x z).trans ⟨fn0_of_function_l K,fn0_function_l K⟩,
    fun z => (y z).trans ⟨fn0_of_function_l K,fn0_function_l K⟩,?_⟩
  by_cases ne : n = o
  · subst n
    have only (r : M.Domain) (hr : M.mem r X) : r = o := by
      apply Z.1.eq_of_same_members
      intro z
      refine iff_of_false (fun hz => ?_) (empty z)
      have f := (x r).mp hr
      obtain ⟨i,_,p⟩ := f.1.1 z hz
      exact empty i (f.input_mem_of_pairMember ⟨z,p,hz⟩)
    intro D dx
    obtainₛ E,law := ⟪z ∈ Y' | ∃ r ∈ D, r ⊆ z⟫
    refine ⟨E,law,?_,?_⟩
    · intro hd
      obtain ⟨r,hr⟩ := u.2.1 D hd
      have eq := Z.1.eq_of_same_members E Y' fun z => (law z).trans
        ⟨And.left,fun hz => ⟨hz,o,only r (dx r hr) ▸ hr,fun i hi => (empty i hi).elim⟩⟩
      exact eq.symm ▸ v.1.2.1
    · intro he
      obtain ⟨z,hz⟩ := v.2.1 E he
      obtain ⟨_,r,hr,_⟩ := (law z).mp hz
      have eq := Z.1.eq_of_same_members D X fun p =>
        ⟨dx p,fun hp => ((only r (dx r hr)).trans (only p hp).symm) ▸ hr⟩
      exact eq.symm ▸ u.1.2.1
  · have me : m ≠ o := by
      rintro rfl
      apply ne
      apply Z.1.eq_of_same_members
      intro i
      refine iff_of_false (fun hi => ?_) (empty i)
      obtain ⟨z,_,p,q,hp⟩ := fs.2.1 i hi
      exact empty i (ft.bound_l (show Rd_entry_d i z t from ⟨p,q,st _ hp⟩)).1
    exact pool.project s t μ ν (a.resolve_left fun h => ne h.1)
      (b.resolve_left fun h => me h.1) st n m X Y' fs ft x y

include pool in
/-- The original seed test quantifies over sequences in the power set
of all words. Every large test in the RQ formulation lies in that power
set, even if it was originally given with an unrelated codomain. -/
theorem marked_threads_iff (words : Fseq_space_d I w P H)
    (fh : M.IsSetFunctionFromTo I h w Y) (fn : Fn0_d w U N)
    (read : ∀ n s μ, M.mem n w → Fn0_d n Y s → M.MemberSubset s h →
      (Rd_entry_d n μ N ↔ Td_tag_source_d o F U₀ n s μ))
    (hw : M.IsOmega w) :
    Rq_thread_complete_d w P N ↔ Td_thread_complete_d Z w o Y P H h F U₀ := by
  constructor
  · intro good C E _ fe large
    refine (good C E fe ?_).imp (fun _ a => ⟨fn0_function_l K a.1,a.2⟩)
    intro n Q nq
    have nw := (fe.bound_l nq).1
    rcases large n Q nq with ⟨rfl,hit⟩ | ⟨s,μ,fs,sh,sm,hit⟩
    · obtain ⟨s,fs,cut,_⟩ := ds_prefix_l I Z hw fh nw
      exact ⟨U₀,(read _ s _ nw (fn0_of_function_l K fs)
        ((ds_restrict_iff_l I fs fh.1).mp cut)).mpr (.inl ⟨rfl,rfl⟩),hit⟩
    · exact ⟨μ,(read _ s _ nw fs sh).mpr (.inr sm),hit⟩
  · intro good C E fe large
    obtain ⟨D,pow⟩ := ZF.exists_powerSet Z H
    have row n Q (nq : Rd_entry_d n Q E) :
        M.mem Q D ∧ ((n = o ∧ M.mem Q U₀) ∨
          ∃ s μ, Fn0_d n Y s ∧ M.MemberSubset s h ∧ Rd_entry_d s μ F ∧ M.mem Q μ) := by
      obtain ⟨μ,nm,hit⟩ := large n Q nq
      have nw := (fn.bound_l nm).1
      obtain ⟨s,fs,cut,_⟩ := ds_prefix_l I Z hw fh nw
      have sh := (ds_restrict_iff_l I fs fh.1).mp cut
      have f := fn0_of_function_l K fs
      have r := (read n s μ nw f sh).mp nm
      obtain ⟨X,space,u,_⟩ := pool.source_l Z f r
      refine ⟨(pow Q).mpr (fun x hx =>
        (words x).mpr ⟨n,nw,(space x).mp (u.1.1 Q hit x hx)⟩),?_⟩
      rcases r with ⟨eq,rfl⟩ | sm
      · exact .inl ⟨eq,hit⟩
      · exact .inr ⟨s,μ,f,sh,sm,hit⟩
    have ft := fn0_function_l K fe
    have fd : M.IsSetFunctionFromTo I E w D := by
      refine ⟨ft.1,ft.2.1,?_⟩
      intro n nw
      obtain ⟨Q,_,nq⟩ := ft.2.2 n nw
      exact ⟨Q,(row n Q nq).1,nq⟩
    exact (good D E pow (fn0_of_function_l K fd) (fun n Q nq => (row n Q nq).2)).imp
      fun _ a => ⟨fn0_of_function_l K a.1,a.2⟩

variable {T W R B E : M.Domain}
    (domain : ∀ s, M.mem s S ↔ M.mem s T ∧ ∃ m n, M.SuccessorOf n m ∧ Fn0_d n Y s)

include pool empty domain in
private theorem marked_value (hw : M.IsOmega w) {n s : M.Domain}
    (nw : M.mem n w) (fs : Fn0_d n Y s) (st : M.mem s T) :
    ∃ μ, M.mem μ U ∧ Td_tag_source_d o F U₀ n s μ ∧
      ∀ ν, Td_tag_source_d o F U₀ n s ν → μ = ν := by
  by_cases eq : n = o
  · refine ⟨U₀,(pool.members _).mpr (.inr rfl),.inl ⟨eq,rfl⟩,?_⟩
    rintro ν (⟨_,rfl⟩ | e)
    · rfl
    · obtain ⟨_,m,k,succ,f⟩ := (domain s).mp (pool.function.input_mem_of_pairMember e)
      have ko := (f.domain_eq_l Z.1 fs).trans eq
      exact (empty m (ko ▸ succ.predecessor_mem)).elim
  · have ne : ∃ i, M.mem i n := by
      apply Classical.byContradiction
      intro no
      exact eq (Z.1.eq_of_same_members n o fun i => iff_of_false (fun hi => no ⟨i,hi⟩) (empty i))
    obtain ⟨m,_,succ⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ne
    obtain ⟨μ,hu,e⟩ := pool.function.2.2 s ((domain s).mpr ⟨st,m,n,succ,fs⟩)
    exact ⟨μ,hu,.inr e,fun ν r => pool.function.1.2 s μ ν e (r.resolve_left fun h => eq h.1)⟩

include pool empty domain in
private theorem marked_tower (hw : M.IsOmega w)
    (fh : M.IsSetFunctionFromTo I h w Y)
    (legal : ∀ n s, M.mem n w → Fn0_d n Y s → M.MemberSubset s h → M.mem s T) :
    ∃ N, Fn0_d w U N ∧ Td_coherent_tower_d P N ∧
      ∀ n s μ, M.mem n w → Fn0_d n Y s → M.MemberSubset s h →
        (Rd_entry_d n μ N ↔ Td_tag_source_d o F U₀ n s μ) := by
  obtainₛ (point) N,fn,law := ⟪n ∈ w ↦ μ ∈ U |
    ∃ s, fn0_sat_l(n,Y,s) ∧ s ⊆ h ∧ Td_tag_source_d(o,F,U₀,n,s,μ)⟫ using I
  case value =>
    intro n nw
    obtain ⟨s,f,cut,_⟩ := ds_prefix_l I Z hw fh nw
    have sh := (ds_restrict_iff_l I f fh.1).mp cut
    have fs := fn0_of_function_l K f
    obtain ⟨μ,hu,r,uniq⟩ := marked_value Z pool empty domain hw nw fs (legal n s nw fs sh)
    refine ⟨μ,hu,⟨s,fs,sh,r⟩,?_⟩
    rintro ν ⟨t,ft,th,b⟩
    obtain rfl := ((ds_restrict_iff_l I (fn0_function_l K ft) fh.1).mpr th).eq Z.1 cut
    exact uniq ν b
  refine ⟨N,fn0_of_function_l K fn,?_,?_⟩
  · intro n m μ ν a b nm
    obtain ⟨_,s,fs,sh,r⟩ := (law n μ).mp a
    obtain ⟨_,t,ft,th,q⟩ := (law m ν).mp b
    have f := fn0_function_l K fs
    have g := fn0_function_l K ft
    have st := ds_prefix_mono_l I f g.1 ((ds_restrict_iff_l I f fh.1).mpr sh)
      ((ds_restrict_iff_l I g fh.1).mpr th) nm
    exact marked_project Z pool empty fs ft st r q
  · intro n s μ nw fs sh
    refine (law n μ).trans ⟨?_,fun a => ⟨nw,s,fs,sh,a⟩⟩
    rintro ⟨_,t,ft,th,b⟩
    have eq := ((ds_restrict_iff_l I (fn0_function_l K ft) fh.1).mpr th).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l K fs) fh.1).mpr sh)
    exact eq ▸ b

include pool empty domain in
/-- Compose a prefix decoder with the seed table once, before any
infinite real is chosen. In particular two reals cannot choose different
measures at a common prefix. -/
theorem homogeneous_of_marked_threads (real : Baire_d I w R)
    (words : Fseq_space_d I w P H) (pref : Fseq_space_d I w w W)
    (decode : Fn0_d W T E)
    (length : ∀ n s t, M.mem n w → Fn0_d n w s → Rd_entry_d s t E → Fn0_d n Y t)
    (paths : ∀ x, M.mem x R → ∃ h, M.IsSetFunctionFromTo I h w Y ∧
      (∀ s t, Rd_entry_d s t E → M.MemberSubset s x → M.MemberSubset t h) ∧
      (M.mem x B ↔ Td_thread_complete_d Z w o Y P H h F U₀)) :
    Homogeneous (M := M) w R B κ := by
  have hw := real.1
  have mem s : M.mem s W ↔ ∃ n, M.mem n w ∧ Fn0_d n w s := by
    rw [pref s]
    exact ⟨fun ⟨n,nw,fs⟩ => ⟨n,nw,fn0_of_function_l K fs⟩,
      fun ⟨n,nw,fs⟩ => ⟨n,nw,fn0_function_l K fs⟩⟩
  obtainₛ (point) G,fg,law := ⟪s ∈ W ↦ μ ∈ U | ∃ n t, fn0_sat_l(n,w,s) ∧
    rd_entry0_sat_l(s,t,E) ∧ Td_tag_source_d(o,F,U₀,n,t,μ)⟫ using I
  case value =>
    intro s sw
    obtain ⟨n,nw,fs⟩ := (mem s).mp sw
    obtain ⟨t,ht,st⟩ := decode.2.1 s sw
    obtain ⟨μ,hu,r,uniq⟩ := marked_value Z pool empty domain hw nw (length n s t nw fs st) ht
    refine ⟨μ,hu,⟨n,t,fs,st,r⟩,?_⟩
    rintro ν ⟨m,v,f,sv,b⟩
    obtain rfl := f.domain_eq_l Z.1 fs
    obtain rfl := unique_edge decode sv st
    exact uniq ν b
  refine ⟨P,W,U,G,mem,fn0_of_function_l K fg,?_,?_⟩
  · intro n s μ nw fs sm
    obtain ⟨_,m,t,f,st,r⟩ := (law _ _).mp sm
    obtain rfl := f.domain_eq_l Z.1 fs
    obtain ⟨X,x,u,c⟩ := pool.source_l Z (length _ _ _ nw fs st) r
    exact ⟨X,fun z => (x z).trans ⟨fn0_of_function_l K,fn0_function_l K⟩,u,c⟩
  intro x hx
  obtain ⟨h,fh,along,test⟩ := paths x hx
  have legal n t (nw : M.mem n w) (ft : Fn0_d n Y t) (th : M.MemberSubset t h) :
      M.mem t T := by
    have fx := (real.2 x).mp hx
    obtain ⟨s,f,cut,_⟩ := ds_prefix_l I Z hw fx nw
    obtain ⟨v,hv,sv⟩ := decode.2.1 s ((pref s).mpr ⟨n,nw,f⟩)
    have fv := length n s v nw (fn0_of_function_l K f) sv
    have vh := along s v sv ((ds_restrict_iff_l I f fx.1).mp cut)
    have eq := ((ds_restrict_iff_l I (fn0_function_l K fv) fh.1).mpr vh).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l K ft) fh.1).mpr th)
    exact eq ▸ hv
  obtain ⟨N,fn,coh,read⟩ := marked_tower Z pool empty domain hw fh legal
  refine ⟨N,fn,?_,coh,test.trans (marked_threads_iff Z pool words fh fn read hw).symm⟩
  intro n s μ nw fs sx sm
  obtain ⟨_,m,t,f,st,r⟩ := (law _ _).mp sm
  obtain rfl := f.domain_eq_l Z.1 fs
  exact (read _ t μ nw (length _ s t nw fs st) (along s t st sx)).mpr r

section Windszus
variable (CM : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l CM
local_alias "IC" => kp_pair_l (ZF.modelsKP ZC)

/-- A version of the Windszus construction for the copied runs in the
demand library. Choose the set of bad branches and classify it by
internal well-foundedness before receiving any decoder. All total
synchronous readings of the legal marked tree then give homogeneous
sets of reals, with the requested degree at the root. -/
theorem homogeneous_of_marked_copy {c X C V A π α d a R₀ S₀ : M.Domain}
    {m : Td_mark_context_m M} (real : Baire_d IC w R)
    (marks : Td_mark_pool_d ZC w o c X C V m)
    (zero : ∀ x, ¬ M.mem x o) (count : M.CardinalLessOrEqual IC X w)
    (src : Smdl_d IC c X R₀) (dst : Smem_d IC d A S₀) (map : Smap_d IC w c d X A π)
    (rank : V_d IC α A) (lim : M.IsLimitOrdinal α)
    (aD : M.mem a (m.g 6)) (aγ : Rd_entry_d a (m.g 5) (m.g 4))
    (aκ : Rd_entry_d a κ π) (ok : M.IsOrdinal κ) :
    ∃ z W' t L' Bad, Td_work_pool_d ZC m o X A π z W' α t L' ∧
      Td_bad_marks_d ZC w L' Bad m ∧
      ∀ W E B, Fseq_space_d IC w w W → Fn0_d W m.T E →
        (∀ n s v, M.mem n w → Fn0_d n w s → Rd_entry_d s v E → Fn0_d n m.Y v) →
        (∀ x, M.mem x R → ∃ h, M.IsSetFunctionFromTo IC h w m.Y ∧ Branch_d m.B m.T h ∧
          (∀ s v, Rd_entry_d s v E → M.MemberSubset s x → M.MemberSubset v h) ∧
          (M.mem x B ↔ ¬ M.mem h Bad)) →
        Homogeneous (M := M) w R B κ := by
  let zf := ZC
  have hw := real.1
  obtain ⟨P₀,τ,η,W',z,t,L',budget,work⟩ := marks.rank_work_l zf CM hw src dst map rank lim
  have lf := work.pool.elim fun _ ⟨_,_,_,_,_,table⟩ => table.function.1
  have mt : Td_mark_tree_d zf w m.F m.L m.Y m.B m.T := marks.time ▸ marks.tree
  obtain ⟨Bad,bad⟩ := td_bad_mark_set_l zf hw mt lf
  obtain ⟨_,_,_,desc⟩ := bad.descents_l zf CM marks hw work zero budget.regular
    budget.omega budget.rank
  obtain ⟨_,number⟩ := bad.real_codes_l zf hw (marks.countable count) budget.power
  obtain ⟨_,cont⟩ := budget.cardinal.2.symm zf IC
  have small := ZF.exists_compositionInjection zf IC number cont.1
  obtain ⟨_,lt,bound⟩ := desc.root_bound_l zf CM bad marks hw work zero
    budget.regular budget.omega budget.rank budget.continuum_lt small
  obtain ⟨_,_,_,seeds⟩ := desc.seed_table_l zf CM bad marks work zero number
  obtain ⟨_,_,letters⟩ := seeds.support_l zf hw number budget.rank
    budget.regular.isLimitOrdinal budget.omega budget.power lt
  obtain ⟨χ,succ⟩ := ZF.exists_hartogsNumber zf IC τ
  obtain ⟨_,_,_,cm,km⟩ := seeds.measure_pool_l zf CM letters desc bad marks work hw count
    zero number budget.power budget.cardinal succ budget.closed lt budget.rank
    budget.regular.isLimitOrdinal budget.omega bound aD aγ aκ ok
  refine ⟨z,W',t,L',Bad,work,bad,?_⟩
  intro W E B pref decode length paths
  apply homogeneous_of_marked_threads zf km zero seeds.domain real letters.words pref decode length
  intro x hx
  obtain ⟨h,fh,path,along,test⟩ := paths x hx
  refine ⟨h,fh,along,test.trans ⟨?_,?_⟩⟩
  · intro clean
    obtain ⟨f,b,U,_,_,_,tree,_,trace,hist,root,cut⟩ :=
      marks.marked_run_l zf CM work zero fh path
    have good := Classical.byContradiction fun no =>
      clean ((bad.bad fh path trace cut hist.diagram).mpr no)
    exact seeds.thread_complete_l zf CM letters desc bad marks work zero number
      budget succ lt bound cm tree hist root cut fh.1 trace good
  · intro threads hb
    exact seeds.thread_bad_l zf letters bad mt hw zero number cm hb threads

end Windszus

end UltimateL.Sealing.Measure.Word
