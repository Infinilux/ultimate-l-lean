import UBOrdHomClosedWin
import OrdGameTrace
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem empty_ordinal_game {w γ F π A : M.Domain}
    (hw : M.IsOmega w) (empty : ∀ a,¬ M.mem a γ) :
    ∃ ρ,OrdWinner Z false w γ F ρ (PullPay π A) := by
  obtain ⟨e,zero,ew⟩ := hw.1.1
  obtain ⟨J₀,own⟩ := gm_turns_l Z false w γ F
  have no s : ¬ M.mem s J₀ := by
    intro so
    obtain ⟨_,n,nw,sf,odd⟩ := (own s).mp so
    classical
    have ne : ∃ i,M.mem i n := Classical.byContradiction fun h=>
      odd (gm_even_zero_l J Z hw (fun i ii=>h ⟨i,ii⟩))
    obtain ⟨i,ii⟩ := ne
    obtain ⟨a,ag,ia⟩ := sf.2.1 i ii
    exact empty a ag
  have eq : J₀=e := Z.1.eq_of_same_members J₀ e fun s=>iff_of_false (no s) (zero s)
  refine ⟨e,⟨J₀,own,eq.symm ▸ fn0_of_function_l K (ds_empty_fun_l J (X:=γ) zero)⟩,?_⟩
  intro x xf _
  obtain ⟨a,ag,_⟩ := xf.2.1 e ew
  exact (empty a ag).elim

set_option maxHeartbeats 1800000 in
include Z in
/-- Arbitrary internal ordinal alphabet games obtained by continuous
pullback of a real set with a high homogeneous representation.
Both actual strategies are supplied, not only complementarity or
a metatheoretic game. -/
theorem high_projection_game {w R γ A k : M.Domain}
    (real : Baire_d J w R) (og : M.IsOrdinal γ)
    (γk : M.mem γ k) (wk : M.mem w k) (hom : HighRawHom Z w k A)
    {U F π : M.Domain} (runs : M.IsFunctionSpace J U w γ)
    (finite : Fseq_space_d J w γ F) (πfn : Fn0_d U R π)
    (cont : OrdContinuous (D:=M) w γ U R π) :
    ∃ b : Bool,∃ σ,OrdWinner Z b w γ F σ (PullPay π A) := by
  classical
  have hw := real.1
  by_cases ne : ∃ d,M.mem d γ
  · obtain ⟨d,dg⟩ := ne
    obtain ⟨p,q,I,G,T,Ctab,Utab,op,index,pair,space,tree,tab,rows,hom,proj⟩ := hom
    obtain ⟨e,empty,ew⟩ := hw.1.1
    obtain ⟨o,suc,ow⟩ := hw.1.2 e ew
    have ne : e≠o := fun eq=>empty e (eq.symm ▸ suc.predecessor_mem)
    obtain ⟨V,words⟩ := ZF.fseq_space_exists_l J Z hw p
    have ef := (finite e).mpr ⟨e,ew,ds_empty_fun_l J empty⟩
    have ev := (words e).mpr ⟨e,ew,ds_empty_fun_l J empty⟩
    obtain ⟨L,clock,cl⟩ := create_prefix_clock (R:=R) (U:=U) (π:=π) Z hw finite
    have cLaw s k (sk : Rd_entry_d s k L) := ((cl s k).mp sk).2.2
    obtain ⟨O,ofn,ol⟩ := prefix_output_exists Z hw dg runs finite index real πfn clock cLaw
    have oLaw s v (sv : Rd_entry_d s v O) := ((ol s v).mp sv).2.2
    obtain ⟨S,E,B,A₀,arena⟩ := make_hom_arena (w:=w) (γ:=γ) (p:=p) (q:=q) (F:=F) (V:=V)
      (L:=L) (O:=O) (T:=T) (e:=e) (o:=o) Z ne
    obtain ⟨Q,H,r,attr⟩ := attractor_fixed_rank Z (F:=S) (E:=E) (B:=B) (U:=A₀)
    obtain ⟨Λ,ordΛ,f,fi⟩ := arena_wellorderable Z hw og op ew ow finite words arena
    obtain ⟨σ,sig,policy⟩ := hom_policy Z ordΛ fi attr
    obtain ⟨τ,τfn,digit⟩ := hom_digit_table (w:=w) (F:=F) (V:=V) (e:=e) (o:=o) Z sig dg
    obtain ⟨root,start⟩ := hom_state_exists Z e e e
    by_cases rq : M.mem root Q
    · exact ⟨false,hom_open_win Z hw empty ew real runs πfn finite words index clock cLaw ofn oLaw tab rows hom proj
        γk wk dg arena attr start rq sig policy digit τfn⟩
    · exact ⟨true,hom_closed_win Z hw empty ew ev real runs πfn cont finite words clock cLaw ofn oLaw pair space tree proj
        arena attr start rq sig policy digit τfn⟩
  · exact ⟨false,empty_ordinal_game Z hw (fun a ag=>ne ⟨a,ag⟩)⟩

/-- Direct match for the principal-envelope reduction. -/
theorem actual_high_projection_games :
    ∀ (H : Structure.{0}) (L : H.Models ZF)
    (w R θ γ A k : H.Domain), Baire_d (kp_pair_l (ZF.modelsKP L)) w R →
    AD_d (kp_pair_l (ZF.modelsKP L)) → Dc_d (kp_pair_l (ZF.modelsKP L)) w →
    Theta (kp_pair_l (ZF.modelsKP L)) R θ → H.mem γ θ → H.MemberSubset A R →
    H.mem γ k → H.mem w k → HighRawHom L w k A → ∀ U,
    H.IsFunctionSpace (kp_pair_l (ZF.modelsKP L)) U w γ → ∀ F,
    Fseq_space_d (kp_pair_l (ZF.modelsKP L)) w γ F → ∀ π, Fn0_d U R π →
    OrdContinuous w γ U R π → ∃ b : Bool, ∃ σ, OrdWinner L b w γ F σ (PullPay π A) := by
  intro H L w R θ γ A k real ad dc th gt sub γk wk hom U runs F finite π fn cont
  exact high_projection_game L real (th.1.mem gt) γk wk hom runs finite fn cont

theorem actual_scs_ordinal_games {w R θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) : ScsOrdinalGames Z w R θ := by
  intro γ gt A two U runs F finite π fn cont
  obtain ⟨k,γk,wk,hom⟩ := gh_scs_high_hom Z real ad dc th gt two
  exact high_projection_game Z real (th.1.mem gt) γk wk hom runs finite fn cont

#print axioms high_projection_game
#print axioms actual_high_projection_games
#print axioms actual_scs_ordinal_games
end UltimateL.HODSeat.UBScaleSource
