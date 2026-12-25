import UltimateL_WoodinIssue30VirtualCapture
/-!
# Issue 30: all cuts of a true endpoint and agreement through it

The witnessing graph is actually restricted at each earlier ordinal.
In the lower readout model no enumerability, actual chart at the
same index, or chosen system of codes is assumed.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


theorem issue30_rank_prefix {w S h ξ z η : M.Domain}
    (hit : Issue30AtRank Z w S h ξ z) (earlier : M.mem η ξ) :
    ∃ r, Issue30AtRank Z w S h η r := by
  obtain ⟨A,R,F,a,chart,⟨ox,δ,f,su,fn,_,pred⟩,_⟩ := hit
  have oy := ox.mem earlier
  obtain ⟨γ,og,sy⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oy
  have inc : M.MemberSubset γ δ := by
    intro i ig
    apply (su i).mpr
    left
    rcases (sy i).mp ig with lt | eq
    · exact ox.transitive _ earlier _ lt
    · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ earlier
  obtainₛ (point) g, gn, graph := ⟪i ∈ γ ↦ b ∈ A | entry_sat_l(i,b,f)⟫ using I
  case value =>
    intro i ig
    obtain ⟨b,ba,ib⟩ := fn.2.2 i (inc i ig)
    exact ⟨b,ba,ib,fun t it => fn.1.2 i b t ib it⟩
  obtain ⟨b,ba,top⟩ := gn.2.2 η sy.predecessor_mem
  obtain ⟨r,br⟩ := (chart.1.2.2.2.2.2.2.2.1 b).mp ba
  refine ⟨r,A,R,F,b,chart,⟨oy,γ,g,sy,gn,top,?_⟩,br⟩
  intro i ig x xa ix t ta
  apply (pred i (inc i ig) x xa ((graph i x).mp ix).2 t ta).trans
  constructor
  · rintro ⟨k,ki,kt⟩
    exact ⟨k,ki,(graph k t).mpr ⟨og.transitive _ ig _ ki,kt⟩⟩
  · rintro ⟨k,ki,kt⟩
    exact ⟨k,ki,((graph k t).mp kt).2⟩

theorem issue30_rank_segment {w S h ξ z : M.Domain}
    (hit : Issue30AtRank Z w S h ξ z) :
    ∀ η, M.mem η ξ ∨ η = ξ → ∃ r, Issue30AtRank Z w S h η r := by
  rintro η (lt|rfl)
  · exact issue30_rank_prefix Z hit lt
  · exact ⟨z,hit⟩

section
variable (C : M.Models ZFC) {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
local_alias "ZM" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP ZM)

theorem issue30_capture_segment {w L S h ξ : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w w L)
    (typed : Issue30Typed ZM w S) (closed : Issue30Closed (M:=M) w S)
    (safe : Issue30Fence (M:=M) w S L) (fh : Structure.IsSetFunctionFromTo J h w w)
    (ox : M.IsOrdinal ξ)
    {y : N.Domain} (upper : Issue30AtRank ZN (k.map w) (k.map S) (k.map h) (k.map ξ) y) :
    ∀ η, M.mem η ξ ∨ η = ξ →
      ∃ z, Issue30AtRank ZN (k.map w) (k.map S) (k.map h) (k.map η) (k.map z) ∧
        ∀ r, Issue30Virtual ZM w S h η r ↔ r = z := by
  intro η le
  have eq : N.mem (k.map η) (k.map ξ) ∨ k.map η = k.map ξ :=
    le.imp k.mem.mpr (congrArg k.map)
  have oy : M.IsOrdinal η := le.elim (fun lt => ox.mem lt) (fun e => e.symm ▸ ox)
  obtain ⟨r,atR⟩ := issue30_rank_segment ZN upper _ eq
  obtain ⟨z,ez,exactZ⟩ := issue30_virtual_capture C ZN k hw space typed closed safe fh oy atR
  exact ⟨z,ez.symm ▸ atR,exactZ⟩

end

#print axioms issue30_rank_prefix
#print axioms issue30_capture_segment
end UltimateL.Intro.WeakCollapse
