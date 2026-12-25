import UltimateL_WoodinSTBlendTransport

/-! An internal catalogue C of labelled summands. A record stores
((A,f),((P,L),(B,(τ,E₀)))); the same injection f labels conditions
and dense-row numbers in the large arena D. No local strategies
are among the data of C. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ D H C A f P L B τ E₀ E σ : M.Domain}

set_predicate GhSTComponent / ghSTComponent_m (C A f P L B τ E₀) in M :=
  ⟪∃ r ∈ C, ∃ a b c d e, kpair0_sat_l(r,a,b) ∧ kpair0_sat_l(a,A,f) ∧
    kpair0_sat_l(b,c,d) ∧ kpair0_sat_l(c,P,L) ∧ kpair0_sat_l(d,B,e) ∧
    kpair0_sat_l(e,τ,E₀)⟫

structure GhSTCatalogue (w R θ D C E : M.Domain) : Prop where
  emb : ∀ {A f P L B τ E₀}, GhSTComponent (M:=M) C A f P L B τ E₀ →
    M.IsSetInjectionFromTo J f A D
  apart : ∀ {A f P L B τ E₀ A' f' P' L' B' τ' E' a b d},
    GhSTComponent (M:=M) C A f P L B τ E₀ → GhSTComponent (M:=M) C A' f' P' L' B' τ' E' →
    Rd_entry_d a d f → Rd_entry_d b d f' →
    A=A' ∧ f=f' ∧ P=P' ∧ L=L' ∧ B=B' ∧ τ=τ' ∧ E₀=E'
  localCode : ∀ {A f P L B τ E₀}, GhSTComponent (M:=M) C A f P L B τ E₀ →
    M.mem A θ ∧ ∃ V O Runs S, GhLarsonStrongCodeOutput Z w A V O Runs S P L B τ E₀
  unionEq : ∀ x, M.mem x R →
    (M.mem x E ↔ ∃ A f P L B τ E₀, GhSTComponent (M:=M) C A f P L B τ E₀ ∧ M.mem x E₀)

set_predicate GhSTBlendChoice / ghSTBlendChoice_m (w C d t) in M using Z, J, Z.1 :=
  ⟪∃ A f P L B τ E₀ a, GhSTComponent(C,A,f,P,L,B,τ,E₀) ∧ rd_entry0_sat_l(a,d,f) ∧
    ∃ V O Runs S σ, fseq_space_sat_l(w,A,V) ∧
      (∀ y, y ∈ Runs ↔ Fn0_d(w,A,y)) ∧ O ⊆ w ∧ Gs_parity_d(w,O) ∧
      GhOrdinalWin[true] (w,A,V,O,Runs,S,σ) ∧
      (∀ y ∈ S, GhLarsonSoundRun(w,P,L,B,τ,E₀,y)) ∧ GhSTImitates(f,V,σ,t)⟫

theorem gh_st_component_choice (real : Baire_d J w R)
    (det : GhOrdinalDeterminacy Z w R θ) (od : M.IsOrdinal D)
    (hist : Fseq_space_d J w D H) (cat : GhSTCatalogue Z w R θ D C E)
    (part : GhSTComponent (M:=M) C A f P L B τ E₀) {a d : M.Domain}
    (ad : Rd_entry_d a d f) :
    ∃ t, Fn0_d H D t ∧ GhSTBlendChoice Z w C d t := by
  have emb := cat.emb part
  obtain ⟨lt,V,O,Runs,S,code⟩ := cat.localCode part
  obtain ⟨W,s,win,spec⟩ := gh_larson_sound_iwin_on_ordinal Z
    (P:=P) (L:=L) (τ:=τ) (E:=E₀) real det lt ⟨a,emb.1.input_mem_of_pairMember ad⟩
    code.histories code.plays code.parity code.denseRows code.digitBound
    (fun y ys => ((code.payoff y).mp ys).1) (fun y ys => ((code.payoff y).mp ys).2)
    code.noSecond
  obtain ⟨t,tf,im⟩ := gh_st_extend_strategy Z od ⟨d,emb.1.output_mem_of_pairMember ad⟩
    hist code.histories emb win.1
  refine ⟨t,tf,A,f,P,L,B,τ,E₀,a,part,ad,V,O,Runs,W,s,code.histories,?_,
    code.turns,code.parity,win,fun y wy => ((spec y).mp wy).2,im⟩
  exact fun y => (code.plays y).trans ⟨fn0_of_function_l K,fn0_function_l K⟩

set_option maxHeartbeats 2300000 in
/-- Each alleged global II strategy admits a countable closed range
on which *every* active local summand reads only its own E₀. -/
theorem gh_st_catalogue_closed_ranges (real : Baire_d J w R) (dc : Dc_d J w)
    (det : GhOrdinalDeterminacy Z w R θ) (od : M.IsOrdinal D)
    (hist : Fseq_space_d J w D H) (cat : GhSTCatalogue Z w R θ D C E) (sf : Fn0_d H D σ) :
    ∃ X, M.MemberSubset X D ∧ M.CardinalLessOrEqual J X w ∧ (∃ x, M.mem x X) ∧
      GhSTStrategyClosed (M:=M) w X σ ∧
      ∀ A f P L B τ E₀, GhSTComponent (M:=M) C A f P L B τ E₀ →
        ∀ Y, GhSTSlice (M:=M) A f X Y → ∀ G x, Fn0_d w w x → GhLarsonFilterOn P L B Y G →
          GhLarsonValueOn w τ G x → M.mem x E₀ := by
  obtain ⟨W,ws⟩ := ZF.exists_functionSpace Z J H D
  obtainₛ U,un := ⟪D ∪ W⟫
  obtainₛ F,_rel,read := ⟪d,t ∈ U | GhSTBlendChoice(w,C,d,t)⟫ using J
  obtain ⟨X,xd,small,nz,sc,each⟩ := gh_st_blend_strategies Z real.1 dc od hist sf F
  refine ⟨X,xd,small,nz,sc,?_⟩
  intro A f P L B τ E₀ part Y slice G x xf filt value
  obtain ⟨a,ag⟩ := filt.2.2.1
  have ay := filt.2.1 a ag
  obtain ⟨_,d,dx,ad⟩ := (slice a).mp ay
  obtain ⟨t,tf,ch⟩ := gh_st_component_choice Z real det od hist cat part ad
  have dt := (read d t).mpr ⟨(un d).mpr (.inl (xd d dx)),
    (un t).mpr (.inr ((ws t).mpr (fn0_function_l K tf))),ch⟩
  obtain ⟨r,_,dr,rc⟩ := each d dx ⟨t,tf,dt⟩
  obtain ⟨_,_,A',f',P',L',B',τ',E',b,other,bd,V,O,Runs,S,s,
    vh,runs,ow,parity,win,sound,copy⟩ := (read d r).mp dr
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := cat.apart part other ad bd
  have plays : M.IsFunctionSpace J Runs w A := fun y =>
    (runs y).trans ⟨fn0_function_l K,fn0_of_function_l K⟩
  have yc := gh_st_slice_closed Z vh (cat.emb part) win.1 copy slice rc
  have ys := gh_st_slice_count Z real.1 (cat.emb part) slice small
  exact gh_st_closed_sound Z real.1 vh plays ow parity win sound
    (fun p py => ((slice p).mp py).1) ⟨a,ay⟩ ys yc G x xf filt value

#print axioms gh_st_component_choice
#print axioms gh_st_catalogue_closed_ranges
end UltimateL.Intro.RankMarker
