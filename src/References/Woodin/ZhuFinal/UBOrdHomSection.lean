import UBOrdHomRunTables
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ x y N R U π : M.Domain}

include Z in
theorem hom_actual_section {s k v μ : M.Domain}
    (hw : M.IsOmega w) (real : Baire_d J w R) (runs : M.IsFunctionSpace J U w γ)
    (clock : Fn0_d F w L)
    (cl : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k)
    (ol : ∀ s v,Rd_entry_d s v O → OrdPrefixOut (M:=M) w R U π L s v)
    (xf : Fn0_d w γ x) (yr : M.mem y R) (xy : Rd_entry_d x y π)
    (nf : Fn0_d w Ctab N)
    (nr : ∀ n U,Rd_entry_d n U N ↔ M.mem n w ∧ PrefixMeasureRow_d w y Utab n U)
    (sec : ∀ n,M.mem n w → ∃ E,Td_section_test_d w p q T y N n E)
    (sx : M.MemberSubset s x) (sk : Rd_entry_d s k L) (sv : Rd_entry_d s v O)
    (vu : Rd_entry_d v μ Utab) :
    Rd_entry_d k μ N ∧
      ∃ X E,Rq_words_d k p X ∧ M.mem E μ ∧
        ∀ b,M.mem b E → HomLegal (M:=M) w p q L O T s b := by
  have kw := (clock.bound_l sk).2
  obtain ⟨vf,vy⟩ := output_is_actual_prefix Z hw real runs clock cl (ol s v sv) sk xf sx yr xy
  have ku := (nr k μ).mpr ⟨kw,v,vf,vy,vu⟩
  obtain ⟨E,μ',X,t,ku',eu',wx,tf,ty,tag⟩ := sec k kw
  obtain rfl := (fn0_function_l K nf).1.2 k μ μ' ku ku'
  obtain rfl := run_prefix_unique Z (fn0_of_function_l K ((real.2 y).mp yr)) ⟨vf,vy⟩ ⟨tf,ty⟩
  refine ⟨ku,X,E,wx,eu',fun b be=>?_⟩
  obtain ⟨bx,z,zt,zf,bz⟩ := (tag b).mp be
  exact ⟨k,kw,sk,(wx b).mp bx,v,sv,z,zt,zf,bz⟩

include Z in
theorem hom_request_large {s v μ X C D n a ρ : M.Domain}
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (clock : Fn0_d F w L) (ofn : Fn0_d F I O) (tab : Fn0_d I Ctab Utab)
    (isUltra : ∀ v U,Rd_entry_d v U Utab → ∃ X,Maximal_d (ℳ:=M) X U)
    (fn : Fn0_d S γ τ) (sub : M.MemberSubset X V)
    (sf : M.mem s F) (row : Rd_entry_d s v O) (vu : Rd_entry_d v μ Utab)
    (ultra : Maximal_d (ℳ:=M) X μ) (complete : Ed_complete_d κ X μ)
    (γk : M.mem γ κ) (cu : M.mem C μ)
    (good : HomGoodSet (M:=M) w p q L O T e Q s C)
    (read : ∀ b,M.mem b D ↔ HomRequest Z w γ p q L O T e Q τ n s a b)
    (vote : ∀ s a,Rd_entry_d s a ρ → HomVoteChoice (M:=M) w γ p q L O T e Q τ Utab d s a)
    (follow : Gm_turn_d J false w n → Rd_entry_d s a ρ) :
    M.mem D μ := by
  -- Keep the existing public parameter for compatibility.
  have _ := clock
  have _ := isUltra
  classical
  by_cases own : Gm_turn_d J false w n
  · obtain ⟨c,cg,vc⟩ := hom_vote_from_large Z arena sf row vu fn sub ultra complete γk cu good
    have va : HomVote (M:=M) w γ p q L O T e Q τ Utab s a := by
      rcases vote s a (follow own) with h|h
      · exact h
      · exact (h.2 ⟨c,cg,vc⟩).elim
    obtain ⟨_,v',μ',sv',vu',E,eu,h⟩ := va
    obtain rfl := (fn0_function_l K ofn).1.2 s v v' row sv'
    obtain rfl := (fn0_function_l K tab).1.2 v μ μ' vu vu'
    have eq : D=E := Z.1.eq_of_same_members D E fun b=>(read b).trans
      ((and_congr Iff.rfl ⟨fun a=>a own,fun a _=>a⟩).trans (h b).symm)
    exact eq.symm ▸ eu
  · have eq : D=C := Z.1.eq_of_same_members D C fun b=>(read b).trans
      ((and_iff_left_of_imp fun _ o=>(own o).elim).trans (good b).symm)
    exact eq.symm ▸ cu

#print axioms hom_actual_section
#print axioms hom_request_large
end UltimateL.HODSeat.UBScaleSource
