import UBOrdHomRankStep
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ x : M.Domain}

set_predicate HomRunPrefix / homRunPrefix_m (γ x n s) in M :=
  ⟪Fn0_d(n,γ,s) ∧ s ⊆ x⟫

set_predicate HomRunClock / homRunClock_m (γ x L n k) in M :=
  ⟪∃ s, HomRunPrefix(γ,x,n,s) ∧ rd_entry0_sat_l(s,k,L)⟫

set_predicate HomRunReqSet / homRunReqSet_m (w γ p q L O T e Q τ x n D) in M using Z :=
  ⟪∃ s a, HomRunPrefix(γ,x,n,s) ∧ rd_entry0_sat_l(n,a,x) ∧
    ∀ b, b ∈ D ↔ HomRequest(w,γ,p,q,L,O,T,e,Q,τ,n,s,a,b)⟫

include Z in
theorem run_prefix_unique (xf : Fn0_d w γ x) {n s t : M.Domain}
    (a : HomRunPrefix (M:=M) γ x n s) (b : HomRunPrefix (M:=M) γ x n t) : s=t := by
  exact ((ds_restrict_iff_l J (fn0_function_l K a.1) (fn0_function_l K xf).1).mpr a.2).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K b.1) (fn0_function_l K xf).1).mpr b.2)

include Z in
theorem hom_run_tables (hw : M.IsOmega w) (finite : Fseq_space_d J w γ F)
    (words : Fseq_space_d J w p V) (clock : Fn0_d F w L)
    (xf : Fn0_d w γ x) :
    ∃ K₀ C D,Fn0_d w w K₀ ∧ Fn0_d w C D ∧
      (∀ n k,Rd_entry_d n k K₀ ↔ M.mem n w ∧ HomRunClock (M:=M) γ x L n k) ∧
      (∀ n A,Rd_entry_d n A D → HomRunReqSet Z w γ p q L O T e Q τ x n A) := by
  obtainₛ (point) K₀,kf,kr := ⟪n ∈ w ↦ k ∈ w | HomRunClock(γ,x,L,n,k)⟫ using J
  case value =>
    intro n nw
    obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    obtain ⟨k,kw,sk⟩ := clock.2.1 s ((finite s).mpr ⟨n,nw,sf⟩)
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sr
    refine ⟨k,kw,⟨s,⟨fn0_of_function_l K sf,sx⟩,sk⟩,?_⟩
    rintro l ⟨t,tx,tl⟩
    obtain rfl := run_prefix_unique Z xf ⟨fn0_of_function_l K sf,sx⟩ tx
    exact (fn0_function_l K clock).1.2 s k l sk tl
  obtain ⟨C,pow⟩ := ZF.exists_powerSet Z V
  obtainₛ (point) D,df,dr := ⟪n ∈ w ↦ D ∈ C | HomRunReqSet(w,γ,p,q,L,O,T,e,Q,τ,x,n,D)⟫ using J
  case value =>
    intro n nw
    obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sr
    obtain ⟨a,ag,na⟩ := xf.2.1 n nw
    obtainₛ D,dd := ⟪b ∈ V | HomRequest(w,γ,p,q,L,O,T,e,Q,τ,n,s,a,b)⟫
    have law b : M.mem b D ↔ HomRequest Z w γ p q L O T e Q τ n s a b :=
      (dd b).trans (and_iff_right_of_imp fun h=>by
        obtain ⟨k,kw,_,bf,_⟩ := h.1.1
        exact (words b).mpr ⟨k,kw,fn0_function_l K bf⟩)
    refine ⟨D,(pow D).mpr (fun b bd=>((dd b).mp bd).1),
      ⟨s,a,⟨fn0_of_function_l K sf,sx⟩,na,law⟩,?_⟩
    rintro A ⟨t,c,tx,nc,al⟩
    obtain rfl := run_prefix_unique Z xf ⟨fn0_of_function_l K sf,sx⟩ tx
    obtain rfl := (fn0_function_l K xf).1.2 n a c na nc
    exact Z.1.eq_of_same_members D A fun b=>(law b).trans (al b).symm
  exact ⟨K₀,C,D,fn0_of_function_l K kf,fn0_of_function_l K df,kr,fun n A na=>((dr n A).mp na).2⟩

include Z in
theorem run_req_read {n s a D : M.Domain} (xf : Fn0_d w γ x)
    (h : HomRunReqSet Z w γ p q L O T e Q τ x n D)
    (sx : HomRunPrefix (M:=M) γ x n s) (na : Rd_entry_d n a x) :
    ∀ b,M.mem b D ↔ HomRequest Z w γ p q L O T e Q τ n s a b := by
  obtain ⟨t,c,tx,nc,read⟩ := h
  obtain rfl := run_prefix_unique Z xf sx tx
  obtain rfl := (fn0_function_l K xf).1.2 n a c na nc
  exact read

#print axioms hom_run_tables
#print axioms run_req_read
end UltimateL.HODSeat.UBScaleSource
