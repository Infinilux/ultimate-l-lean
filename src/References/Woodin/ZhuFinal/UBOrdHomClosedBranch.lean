import UBOrdHomClosedRun
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ R U π root P G M₀ B₀ x ρ W : M.Domain}

set_predicate ClosedNestBad / closedNestBad_m (w W n b m) in M :=
  ⟪m ∈ w ∧ n ⊆ m ∧ ∃ c, rd_entry0_sat_l(m,c,W) ∧ ¬ b ⊆ c⟫

include Z in
theorem closed_all_nested (hw : M.IsOmega w) (wf : Fn0_d w V W)
    (next : ∀ n m b c,M.mem n w → M.SuccessorOf m n →
      Rd_entry_d n b W → Rd_entry_d m c W → M.MemberSubset b c)
    {n m b c : M.Domain} (nb : Rd_entry_d n b W) (mc : Rd_entry_d m c W)
    (nm : M.MemberSubset n m) : M.MemberSubset b c := by
  classical
  apply Classical.byContradiction
  intro no
  obtainₛ C,cs := ⟪m ∈ w | ClosedNestBad(w,W,n,b,m)⟫
  obtain ⟨j,jC,min⟩ := KP.mem_minimal_exists_d K ⟨m,(cs m).mpr
    ⟨(wf.bound_l mc).1,(wf.bound_l mc).1,nm,c,mc,no⟩⟩
  obtain ⟨_,jw,nj,v,jv,bad⟩ := (cs j).mp jC
  have nw := (wf.bound_l nb).1
  have ow := hw.isOrdinal K
  have nj' : M.mem n j := by
    rcases ow.compare_eq_l Z.1 nw jw with eq|lt|gt
    · subst j
      exact (bad ((fn0_function_l K wf).1.2 n b v nb jv ▸ fun _ h=>h)).elim
    · exact lt
    · exact (KP.mem_irrefl_d K j (nj j gt)).elim
  obtain ⟨i,iw,suc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z jw ⟨n,nj'⟩
  have ni : M.MemberSubset n i := by
    rcases (suc n).mp nj' with lt|eq
    · exact (ow.mem iw).transitive.memberSubset lt
    · exact fun a ha=>eq a |>.mp ha
  obtain ⟨u,_,iu⟩ := wf.2.1 i iw
  have bu : M.MemberSubset b u := Classical.byContradiction fun h=>
    min i ((cs i).mpr ⟨iw,iw,ni,u,iu,h⟩) suc.predecessor_mem
  exact bad (fun a ab=>next i j u v iw suc iu jv a (bu a ab))

include Z in
theorem closed_run_legal {n s b : M.Domain}
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (safe : ∀ n,M.mem n w → ¬ ClosedRunBad (M:=M) γ x M₀ e Q n)
    (nw : M.mem n w) (sf : M.mem s F) (bv : M.mem b V)
    (sx : HomRunPrefix (M:=M) γ x n s) (sb : Rd_entry_d s b M₀)
    (attr : RankedAttractor Z S E B A Q H r) :
    HomLegal (M:=M) w p q L O T s b := by
  classical
  obtain ⟨z,sz⟩ := hom_state_exists Z e s b
  obtain ⟨zs,zb,_⟩ := hom_complete_facts Z arena sf bv sz sx.1 nw
  apply Classical.byContradiction
  intro no
  exact safe n nw ⟨s,b,z,sx,sb,sz,attr.includesBad z zs (zb.mpr no)⟩

set_option maxHeartbeats 1500000 in
include Z in
theorem closed_branch_witness
    (hw : M.IsOmega w) (real : Baire_d J w R) (runs : M.IsFunctionSpace J U w γ)
    (πfn : Fn0_d U R π) (cont : OrdContinuous (D:=M) w γ U R π)
    (finite : Fseq_space_d J w γ F) (clock : Fn0_d F w L)
    (cl : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k)
    (wf : Fn0_d w V W) (wr : ∀ n b,Rd_entry_d n b W ↔ M.mem n w ∧ ClosedRunValue (M:=M) γ x M₀ n b)
    (xf : Fn0_d w γ x) (mf : Fn0_d F V M₀)
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (attr : RankedAttractor Z S E B A Q H r)
    (safe : ∀ n,M.mem n w → ¬ ClosedRunBad (M:=M) γ x M₀ e Q n)
    (next : ∀ n m b c,M.mem n w → M.SuccessorOf m n →
      Rd_entry_d n b W → Rd_entry_d m c W → M.MemberSubset b c) :
    ∃ b,Fn0_d w p b ∧ ∀ n v,Rd_entry_d n v W → M.MemberSubset v b := by
  have ctx n v (nv : Rd_entry_d n v W) : ∃ s k,HomRunPrefix (M:=M) γ x n s ∧ Rd_entry_d s k L ∧
      Fn0_d k p v := by
    obtain ⟨nw,s,sx,sv⟩ := (wr n v).mp nv
    have legal := closed_run_legal Z arena safe nw ((finite s).mpr ⟨n,nw,fn0_function_l K sx.1⟩)
      (wf.bound_l nv).2 sx sv attr
    obtain ⟨k,kw,sk,vf,_⟩ := legal
    exact ⟨s,k,sx,sk,vf⟩
  obtainₛ (point) b,bf,law := ⟪i ∈ w ↦ a ∈ p |
    ∃ n ∈ w, ∃ v, rd_entry0_sat_l(n,v,W) ∧ rd_entry0_sat_l(i,a,v)⟫ using J
  case value =>
    intro i iw
    obtain ⟨j,suc,jw⟩ := hw.1.2 i iw
    obtain ⟨n,s,k,nw,sf,sx,sk,jk⟩ := clock_on_run_cofinal Z hw real runs finite πfn cont clock cl xf jw
    obtain ⟨v,vV,sv⟩ := mf.2.1 s ((finite s).mpr ⟨n,nw,fn0_function_l K sf⟩)
    have nv := (wr n v).mpr ⟨nw,s,⟨sf,sx⟩,sv⟩
    have legal := closed_run_legal Z arena safe nw ((finite s).mpr ⟨n,nw,fn0_function_l K sf⟩)
      vV ⟨sf,sx⟩ sv attr
    obtain ⟨l,lw,sl,vf,_⟩ := legal
    obtain rfl := (fn0_function_l K clock).1.2 s k l sk sl
    obtain ⟨a,ap,ia⟩ := vf.2.1 i (jk i suc.predecessor_mem)
    refine ⟨a,ap,⟨n,nw,v,nv,ia⟩,?_⟩
    rintro b' ⟨m,mw,t,mt,ib⟩
    obtain ⟨s',k',sx',sk',tf⟩ := ctx m t mt
    have ow := hw.isOrdinal K
    rcases ow.compare_eq_l Z.1 nw mw with eq|lt|gt
    · subst m
      obtain rfl := (fn0_function_l K wf).1.2 n v t nv mt
      exact (fn0_function_l K vf).1.2 i a b' ia ib
    · have vt := closed_all_nested Z hw wf next nv mt ((ow.mem mw).transitive.memberSubset lt)
      obtain ⟨z,za,zv⟩ := ia
      exact (fn0_function_l K tf).1.2 i a b' ⟨z,za,vt z zv⟩ ib
    · have tv := closed_all_nested Z hw wf next mt nv ((ow.mem nw).transitive.memberSubset gt)
      obtain ⟨z,zb,zt⟩ := ib
      exact (fn0_function_l K vf).1.2 i a b' ia ⟨z,zb,tv z zt⟩
  refine ⟨b,fn0_of_function_l K bf,fun n v nv z zv=>?_⟩
  obtain ⟨s,k,sx,sk,vf⟩ := ctx n v nv
  have kw := (clock.bound_l sk).2
  obtain ⟨i,ik,a,ap,za⟩ := vf.1 z zv
  have ib := (law i a).mpr ⟨(hw.isOrdinal K).transitive k kw i ik,n,(wf.bound_l nv).1,v,nv,z,za,zv⟩
  obtain ⟨t,ta,tb⟩ := ib
  exact J.unique za ta ▸ tb

#print axioms closed_all_nested
#print axioms closed_run_legal
#print axioms closed_branch_witness
end UltimateL.HODSeat.UBScaleSource
