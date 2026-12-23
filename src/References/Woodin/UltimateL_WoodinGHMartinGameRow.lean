import UltimateL_WoodinGHMartinScoredTower
import UltimateL_Intro_GameBattle
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

/-! Rows defined by *actual* Player II winning strategies in the three-clause
comparison game. Upward closure is derived by reusing the winning strategy;
nonmembership produces a genuine Player I winning strategy under AD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1800000 in
set_predicate GhMartinBallot / ghMartinBallot_m (w R B δ Q D T G P Y n σ E O I X) in M using Z, J, Z.1 :=
  ⟪∃ A S, (∀ r, r ∈ A ↔ (r ∈ R ∧ GhMSLost(w,R,B,δ,Q,D,T,G,P,Y,n,X,σ,E,O,r))) ∧
    gm_win_sat_l[false] (w,R,I,A,S)⟫

variable {w R B δ Q D T G P Y n σ E O I U X A S : M.Domain}

theorem gh_martin_ballot_row (w R B δ Q D T G P Y n σ E O I U : M.Domain) :
    ∃ V, ∀ X, M.mem X V ↔ M.MemberSubset X U ∧ GhMartinBallot Z w R B δ Q D T G P Y n σ E O I X := by
  obtainₛ V,vr := ⟪X ∈ 𝒫(U) | GhMartinBallot(w,R,B,δ,Q,D,T,G,P,Y,n,σ,E,O,I,X)⟫
  exact ⟨V,vr⟩

private theorem gh_martin_score_up {X' l r : M.Domain} (sub : M.MemberSubset X X')
    (win : GhMSScore Z w B δ Q D T G P Y n X l r) : GhMSScore Z w B δ Q D T G P Y n X' l r := by
  rcases win with h|h|⟨lb,rb,g,h,lg,rh,cmp,z,zx,zf,zh⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨lb,rb,g,h,lg,rh,cmp,z,sub z zx,zf,zh⟩)

theorem gh_martin_ballot_up {X' : M.Domain} (sub : M.MemberSubset X X')
    (hold : GhMartinBallot Z w R B δ Q D T G P Y n σ E O I X) :
    GhMartinBallot Z w R B δ Q D T G P Y n σ E O I X' := by
  obtain ⟨A,S,ar,win⟩ := hold
  obtain ⟨A',ar'⟩ := gh_martin_actual_game_payoff Z w R B δ Q D T G P Y n X' σ E O
  refine ⟨A',S,ar',win.1,?_⟩
  intro r rr follow fail
  obtain ⟨_,u,ur,v,vr,x,xr,y,yr,ru,rv,paste1,paste2,scoreBad⟩ := (ar' r).mp fail
  exact win.2 r rr follow ((ar r).mpr ⟨rr,u,ur,v,vr,x,xr,y,yr,ru,rv,paste1,paste2,
    fun score => scoreBad (gh_martin_score_up Z sub score)⟩)

theorem gh_martin_ballot_no_iff (real : Baire_d J w R) (space : Fseq_space_d J w w I) (ad : AD_d J)
    (pay : ∀ r, M.mem r A ↔ M.mem r R ∧ GhMSLost Z w R B δ Q D T G P Y n X σ E O r) :
    (¬ GhMartinBallot Z w R B δ Q D T G P Y n σ E O I X) ↔ ∃ S, Gm_win_d J true w R I A S := by
  constructor
  · intro no
    exact ((ad_iff_l J Z.1 real space).mp ad A (fun r ra => ((pay r).mp ra).1)).resolve_right
      (fun ⟨S,win⟩ => no ⟨A,S,pay,win⟩)
  · rintro ⟨S,win⟩ ⟨A',S',pay',win'⟩
    obtain rfl := Z.1.eq_of_same_members A A' (fun r => (pay r).trans (pay' r).symm)
    obtain ⟨r,rf,one,two⟩ := clash Z real.1 space win.1 win'.1
    have rr := (real.2 r).mpr rf
    exact win'.2 r rr two (win.2 r rr one)

include Z in
private theorem gh_ms_raw_remainder (hw : M.IsOmega w) (nw : M.mem n w) {i : M.Domain} (iw : M.mem i w)
    (ni : ¬ M.mem i n) : ∃ j, M.mem j w ∧ M.IsOrdinalAddition J i n j := by
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem nw) with eq|ins|ns
  · subst i
    obtain ⟨z,zero,zw⟩ := hw.1.1
    exact ⟨z,zw,(ZF.ordinalAddition_zero_iff Z J zero).mpr rfl⟩
  · exact (ni ins).elim
  · obtain ⟨j,add,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z J
      ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem iw) ns
    have jo : M.IsOrdinal j := add.elim fun _ h => h.1.1.1
    exact ⟨j,(ZF.ordinalAddition_right_eq_or_mem Z J ((hw.isOrdinal K).mem nw) jo add).elim
      (fun e => e.symm ▸ iw) (fun ji => (hw.isOrdinal K).transitive i iw j ji),add⟩

theorem gh_martin_paste_exists (real : Baire_d J w R) (nw : M.mem n w) (sf : Fn0_d w w σ)
    {u : M.Domain} (uf : Fn0_d w w u) : ∃ x, M.mem x R ∧ GhMSPaste Z w n σ u x := by
  have hw := real.1
  have ord := hw.isOrdinal K
  have notEarlier {i j} (iw : M.mem i w) (jw : M.mem j w) (add : M.IsOrdinalAddition J i n j) :
      ¬ M.mem i n := by
    intro earlier
    rcases ZF.ordinalAddition_left_eq_or_mem Z J (ord.mem jw) add with eq|lt
    · exact KP.mem_irrefl_d K i (eq ▸ earlier)
    · exact KP.mem_irrefl_d K i ((ord.mem iw).transitive n lt i earlier)
  obtainₛ (point) x,xf,xr := ⟪i ∈ w ↦ b ∈ w | (i ∈ n ∧ rd_entry0_sat_l(i,b,σ)) ∨
    ∃ j ∈ w, ordAdd(i,n,j) ∧ rd_entry0_sat_l(j,b,u)⟫ using J
  case value =>
    intro i iw
    by_cases ins : M.mem i n
    · obtain ⟨b,bw,ib⟩ := sf.2.1 i iw
      refine ⟨b,bw,.inl ⟨ins,ib⟩,?_⟩
      rintro b' (h|⟨j,jw,add,_⟩)
      · exact (fn0_function_l K sf).1.2 i b b' ib h.2
      · exact (notEarlier iw jw add ins).elim
    · obtain ⟨j,jw,add⟩ := gh_ms_raw_remainder Z hw nw iw ins
      obtain ⟨b,bw,jb⟩ := uf.2.1 j jw
      refine ⟨b,bw,.inr ⟨j,jw,add,jb⟩,?_⟩
      rintro b' (h|⟨j',jw',add',jb'⟩)
      · exact (ins h.1).elim
      · obtain rfl := ZF.ordinalAddition_right_injective Z J (ord.mem nw) (ord.mem jw) (ord.mem jw') add add'
        exact (fn0_function_l K uf).1.2 j b b' jb jb'
  exact ⟨x,(real.2 x).mpr xf,fun i iw d => (xr i d).trans (and_iff_right iw)⟩

theorem gh_martin_paste_unique {u x y : M.Domain} (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (h : GhMSPaste Z w n σ u x) (g : GhMSPaste Z w n σ u y) : x = y := by
  apply (fn0_function_l K xf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K yf).1.1
  intro i d
  by_cases iw : M.mem i w
  · exact (h i iw d).trans (g i iw d).symm
  · exact iff_of_false (fun e => iw (xf.bound_l e).1) (fun e => iw (yf.bound_l e).1)

theorem gh_martin_ballot_proper (real : Baire_d J w R) (space : Fseq_space_d J w w I)
    (clock : Turns Z w E O) (nw : M.mem n w) (sf : Fn0_d w w σ)
    (live : ∃ u, M.mem u R ∧ ∃ x, M.mem x R ∧ M.mem x B ∧ GhMSPaste Z w n σ u x)
    (zero : ∀ z, ¬ M.mem z X) : ¬ GhMartinBallot Z w R B δ Q D T G P Y n σ E O I X := by
  rintro ⟨A,S,pay,win⟩
  obtain ⟨u,ur,x,xr,xb,paste⟩ := live
  have uf := (real.2 u).mp ur
  obtain ⟨s,fs,su,_⟩ := clock.join uf uf
  obtain ⟨r,fr,follow,acts⟩ := battle Z false real.1 space win.1 fs
  have ru : Re_d J E r u := restrict_by (Z := Z) clock.left.1 fr uf (by
    intro i m a im ia
    obtain ⟨m',im',ma⟩ := (su.2 i a).mp ia
    obtain rfl := clock.left.1.1.2 i m m' im im'
    exact acts m (clock.left.1.output_mem_of_pairMember im) (clock.even i m im) a ma)
  obtain ⟨v,vf,rv⟩ := re_exists_l J Z clock.right.1 fr
  have vr := (real.2 v).mpr vf
  obtain ⟨y,yr,py⟩ := gh_martin_paste_exists Z real nw sf (fn0_of_function_l K vf)
  have rr := (real.2 r).mpr fr
  refine win.2 r rr follow ((pay r).mpr ⟨rr,u,ur,v,vr,x,xr,y,yr,ru,rv,paste,py,?_⟩)
  rintro (h|h|⟨_,_,_,_,_,_,_,z,zX,_⟩)
  · exact h.1 xb
  · exact h.1 xb
  · exact zero z zX

#print axioms gh_martin_ballot_row
#print axioms gh_martin_ballot_up
#print axioms gh_martin_ballot_no_iff
#print axioms gh_martin_paste_exists
#print axioms gh_martin_paste_unique
#print axioms gh_martin_ballot_proper
end UltimateL.Intro.RankMarker
