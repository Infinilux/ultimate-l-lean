import UltimateL_WoodinSTBlendStrategies
import UltimateL_WoodinGHLarsonOmegaTwoAtlas
import UltimateL_WoodinGHLarsonAtlasProjection

/-! The sound part of a winning first strategy holds on every nonempty
countable range closed under that very strategy.  The second player
can enumerate the range at the successors of all even positions. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w X D H σ R A V O S P L B τ E θ : M.Domain}

include Z in
theorem gh_st_word_mono {n h : M.Domain} (sub : M.MemberSubset X D)
    (hf : Fn0_d n X h) : Fn0_d n D h := by
  have f := fn0_function_l K hf
  apply fn0_of_function_l K
  refine ⟨f.1,f.2.1,?_⟩
  intro i ni
  obtain ⟨p,px,ip⟩ := f.2.2 i ni
  exact ⟨p,sub p px,ip⟩

theorem gh_st_history_mono (sub : M.MemberSubset X D)
    (ws : Fseq_space_d J w X A) (hist : Fseq_space_d J w D H) : M.MemberSubset A H := by
  intro h hh
  obtain ⟨n,nw,hf⟩ := (ws h).mp hh
  exact (hist h).mpr ⟨n,nw,fn0_function_l K (gh_st_word_mono Z sub (fn0_of_function_l K hf))⟩

private theorem gh_st_odd_cover (hw : M.IsOmega w) (sub : M.MemberSubset O w)
    (parity : Gs_parity_d (M:=M) w O)
    (nz : ∃ x, M.mem x X) (small : M.CardinalLessOrEqual J X w) :
    ∃ A F, M.MemberSubset A w ∧ (∀ n, M.mem n O → ¬ M.mem n A) ∧
      M.IsSetFunctionFromTo J F A X ∧ M.IsSetSurjectiveOnto J F A X := by
  obtain ⟨e,ef,onto⟩ := gh_larson_countable_nonempty_onto Z nz small
  obtain ⟨G,gf,go⟩ := gh_even_clock_enumeration Z hw parity sub (fn0_function_l K ef) onto
  obtainₛ A,odd := ⟪n ∈ w | ∃ i ∈ O, KP.succ0_sat_l(n,i)⟫
  have ms {n i j} (io : M.mem i O) (s : M.SuccessorOf n i)
      (r : M.SuccessorOf n j) := Structure.SuccessorOf.predecessor_eq Z.1
    ((hw.isOrdinal K).mem (sub i io)) s r
  obtainₛ (point) F,ff,read := ⟪n ∈ A ↦ x ∈ X | ∃ i ∈ O,
    KP.succ0_sat_l(n,i) ∧ rd_entry0_sat_l(i,x,G)⟫ using J
  case value =>
    intro n na
    obtain ⟨_,i,io,s⟩ := (odd n).mp na
    obtain ⟨x,xx,ix⟩ := gf.2.2 i io
    refine ⟨x,xx,⟨i,io,s,ix⟩,?_⟩
    rintro y ⟨j,_,r,jy⟩
    obtain rfl := ms io s r
    exact gf.1.2 i x y ix jy
  refine ⟨A,F,fun n na => ((odd n).mp na).1,?_,ff,?_⟩
  · intro n no na
    obtain ⟨nw,i,io,s⟩ := (odd n).mp na
    have turn := (gs_parity_iff_l Z hw).mp parity
    exact ((gm_even_successor_l J Z hw (sub i io) s).mp ((turn n nw).mp no))
      ((turn i (sub i io)).mp io)
  intro x xx
  obtain ⟨i,io,ix⟩ := go x xx
  obtain ⟨n,s,nw⟩ := hw.1.2 i (sub i io)
  have na := (odd n).mpr ⟨nw,i,io,s⟩
  exact ⟨n,na,(read n x).mpr ⟨na,i,io,s,ix⟩⟩

theorem gh_st_closed_sound (hw : M.IsOmega w)
    (hist : Fseq_space_d J w D H) (runs : M.IsFunctionSpace J V w D)
    (sub : M.MemberSubset O w) (parity : Gs_parity_d (M:=M) w O)
    (win : GhOrdinalWin (M:=M) true w D H O V S σ)
    (sound : ∀ y, M.mem y S → GhLarsonSoundRun w P L B τ E y)
    (xd : M.MemberSubset X D) (nz : ∃ x, M.mem x X)
    (small : M.CardinalLessOrEqual J X w) (closed : GhSTStrategyClosed (M:=M) w X σ) :
    ∀ G x, Fn0_d w w x → GhLarsonFilterOn P L B X G →
      GhLarsonValueOn w τ G x → M.mem x E := by
  obtain ⟨A,F,aw,off,ff,onto⟩ := gh_st_odd_cover Z hw sub parity nz small
  obtain ⟨Hx,hx⟩ := ZF.fseq_space_exists_l J Z hw X
  obtain ⟨y,yf,_,play,range⟩ := gh_larson_closed_range_play Z hw hx
    (gh_st_history_mono Z xd hx hist) aw ff onto (fn0_function_l K win.1) (by
      intro h hh
      obtain ⟨n,nw,hf⟩ := (hx h).mp hh
      exact closed n nw h (fn0_of_function_l K hf))
  have yd := fn0_function_l K (gh_st_word_mono Z xd (fn0_of_function_l K yf))
  have ys : M.mem y S := by
    apply win.2 y ((runs y).mpr yd)
    intro n nw no h _ hf cut p _ np
    exact play n nw (off n no) h ((ds_restrict_iff_l J (fn0_function_l K hf) yd.1).mpr cut) p np
  have yr : GhLarsonRunRange (M:=M) y X := by
    intro p
    refine ⟨fun px => ?_,?_⟩
    · obtain ⟨i,_,ip⟩ := (range p).mpr px
      exact ⟨i,ip⟩
    · rintro ⟨i,ip⟩
      exact yf.output_mem_of_pairMember ip
  exact fun G x => sound y ys X G x yr

#print axioms gh_st_closed_sound
end UltimateL.Intro.RankMarker
