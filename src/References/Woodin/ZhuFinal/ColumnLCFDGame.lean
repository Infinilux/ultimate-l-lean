import ColumnVpAmbientFailure
import UltimateL_WoodinGHRealSplit
import YesMetaZFC.SetTheory.Descriptive.Game.ClosedDeterminacy

/-! LCFD finite strategic game: a nonempty target of the even track is a
genuine first-player win. All plays, histories, strategies and clocks are
internal objects, including at nonstandard omega. -/
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem game_battle {w R T σ τ : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (s : M.IsSetFunctionFromTo I σ T w)
    (t : M.IsSetFunctionFromTo I τ T w) :
    ∃ x,M.mem x R ∧ Gm_follows_d I true w σ x ∧ Gm_follows_d I false w τ x := by
  let φ : UnarySchema 1 := ⟨closedₛ gm_even_m (𝒞:=kpair_convention_l) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _=>w,fun _=>w⟩
  obtain ⟨J,jr⟩ := ZF.separation_exists_d Z φ ρ w
  have turns n : M.mem n J ↔ M.mem n w ∧ Gm_even_d I w n :=
    (jr n).trans (and_congr_right fun _=>readₛ gm_even_sat_l I Z.1 ..)
  obtain ⟨x,xf,left,right⟩ := cg_battle_l Z (J:=J) real.1 space
    (fn0_of_function_l K s) (fn0_of_function_l K t)
  refine ⟨x,(real.2 x).mpr xf,?_,?_⟩
  · intro n nw turn h cut a na
    exact left n nw ((turns n).mpr ⟨nw,turn⟩) h cut a na
  · intro n nw turn h cut a na
    exact right n nw (fun h=>(turn ((turns n).mp h).2)) h cut a na

theorem game_exclusive {w R T A σ τ : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (s : Gm_win_d I true w R T A σ)
    (t : Gm_win_d I false w R T A τ) : False := by
  obtain ⟨x,xr,l,r⟩ := game_battle Z real space s.1 t.1
  exact t.2 x xr r (s.2 x xr l)

/-- A fixed real can be played along the even coordinates regardless of
the other player's moves. The strategy is its actual finite-history graph. -/
set_predicate FixedEvenRead / fixedEvenRead_m (w L x z h a) in M using Z,I,Z.1 :=
  ⟪∃ n∈w, Fn0_d(n,w,h) ∧
    ((∃i∈w,rd_entry0_sat_l(i,n,L) ∧ rd_entry0_sat_l(i,a,x)) ∨
     ((∀i∈w,¬rd_entry0_sat_l(i,n,L)) ∧ a=z))⟫

theorem fixed_even_strategy {w R T L H x : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (clock : GhExactClock Z w L H) (xr : M.mem x R) :
    ∃ σ,M.IsSetFunctionFromTo I σ T w ∧
      ∀r,M.mem r R→Gm_follows_d I true w σ r→Re_d I L r x := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  let φ : BinarySchema 4 := ⟨closedₛ fixedEvenRead_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i=>[w,L,x,z].get i,fun _=>z⟩
  have read h a : φ.denote ρ h a ↔ FixedEvenRead w L x z h a := by
    simp only [φ,schema_eval,fixedEvenRead_sat_l Z]
    rfl
  have xf := (real.2 x).mp xr
  have total h (ht : M.mem h T) : ∃a,φ.denote ρ h a := by
    obtain ⟨n,nw,hf⟩ := (space h).mp ht
    have fh := fn0_of_function_l K hf
    by_cases yes : ∃i,M.mem i w ∧ Rd_entry_d i n L
    · obtain ⟨i,iw,inL⟩ := yes
      obtain ⟨a,_,ia⟩ := xf.2.2 i iw
      exact ⟨a,(read ..).mpr ⟨n,nw,fh,.inl ⟨i,iw,inL,ia⟩⟩⟩
    · exact ⟨z,(read ..).mpr ⟨n,nw,fh,.inr ⟨fun i iw il=>yes ⟨i,iw,il⟩,fun _=>Iff.rfl⟩⟩⟩
  have uniq h (_ht : M.mem h T) a b (ha : φ.denote ρ h a) (hb : φ.denote ρ h b) : a=b := by
    obtain ⟨n,nw,hf,ha'⟩ := (read ..).mp ha
    obtain ⟨n',_,hf',hb'⟩ := (read ..).mp hb
    have eqN : n'=n := hf'.domain_eq_l Z.1 hf
    subst n'
    rcases ha' with ⟨i,iw,inL,ia⟩|⟨ni,aeq⟩
    · rcases hb' with ⟨j,jw,jnL,jb⟩|⟨nj,beq⟩
      · obtain rfl := clock.turns.left.2 i j n inL jnL
        exact xf.1.2 i a b ia jb
      · exact (nj i iw inL).elim
    · rcases hb' with ⟨j,jw,jnL,jb⟩|⟨_,beq⟩
      · exact (ni j jw jnL).elim
      · exact (Z.1.eq_of_same_members a z aeq).trans (Z.1.eq_of_same_members b z beq).symm
  have range h a (_ht : M.mem h T) (ha : φ.denote ρ h a) : M.mem a w := by
    obtain ⟨n,_,_,yes⟩ := (read ..).mp ha
    rcases yes with ⟨i,_,_,ia⟩|⟨_,eq⟩
    · exact xf.output_mem_of_pairMember ia
    · exact Z.1.eq_of_same_members a z eq ▸ zw
  obtain ⟨σ,sf,sr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ
    (source:=T) (target:=w) total uniq range
  refine ⟨σ,sf,?_⟩
  intro r rr follow
  have rf := (real.2 r).mp rr
  obtain ⟨u,uf,ur⟩ := re_exists_l I Z clock.turns.left.1 rf
  have eq : u=x := by
    apply (fn0_of_function_l K uf).ext_l Z.1 (fn0_of_function_l K xf)
    intro i iw
    obtain ⟨n,nw,inL⟩ := clock.turns.left.1.2.2 i iw
    obtain ⟨a,_,na⟩ := rf.2.2 n nw
    obtain ⟨h,hf,cut,_⟩ := ds_prefix_l I Z real.1 rf nw
    have turn : Gm_turn_d I true w n := clock.turns.even i n inL
    have hs := follow n nw turn h cut a na
    obtain ⟨n',_,hf',hr⟩ := (read ..).mp ((sr h a).mp hs).2
    have same : n'=n := hf'.domain_eq_l Z.1 (fn0_of_function_l K hf)
    subst n'
    have ia : Rd_entry_d i a x := by
      rcases hr with ⟨j,_,jnL,ja⟩|⟨no,_⟩
      · obtain rfl := clock.turns.left.2 j i n jnL inL
        exact ja
      · exact (no i iw inL).elim
    exact ⟨a,(ur.2 i a).mpr ⟨n,inL,na⟩,ia⟩
  exact eq ▸ ur

#print axioms game_battle
#print axioms game_exclusive
#print axioms fixed_even_strategy
end UltimateL.RouteCol.LCFD
