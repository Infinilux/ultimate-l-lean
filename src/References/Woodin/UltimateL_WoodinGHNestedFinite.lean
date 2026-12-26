import UltimateL_WoodinGHNestedHeight
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

/- A successor suffices for each bounded operation. In particular the
cut need not be a regular cardinal. -/
include Z in
theorem gh_nested_larger (lim : M.IsLimitOrdinal κ) (tr : M.TransitiveSet S)
    (ak : M.mem a κ) (bk : M.mem b κ) :
    ∃ d, M.mem d κ ∧ M.mem a d ∧ M.mem b d ∧
      ∃ D, Relative.Ja_value_d S d D ∧ M.TransitiveSet D ∧ Rd_closed_d D ∧ M.MemberSubset d D := by
  obtain ⟨i,ik,ai,bi⟩ := gh_max_nat Z lim.1 ak bk
  obtain ⟨d,si⟩ := KP.exists_successor K i
  have dk := Pmax.Prep.succ_mem_limit_l Z lim ik si
  have od := lim.1.mem dk
  have lt x (xk : M.mem x κ) (xi : M.MemberSubset x i) : M.mem x d := by
    rcases lim.1.compare_eq_l Z.1 xk ik with eq|h|h
    · exact eq.symm ▸ si.predecessor_mem
    · exact od.transitive _ si.predecessor_mem _ h
    · exact (KP.mem_irrefl_d K i (xi i h)).elim
  obtain ⟨D,jd⟩ := ja_value_exists_l S P₀ d
  exact ⟨d,dk,lt a ak ai,lt b bk bi,D,jd,ja_transitive_l S P₀ tr jd,
    (gh_nested_successor Z (lim.1.mem ik) si jd).1,ja_ordinal_subset_l P₀ tr od jd⟩

/- Two larger closed stages suffice for a single actual rud-recursion
certificate; all previous certificates lie in the lower stage. -/
include Z in
theorem gh_nested_rd_next (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (bc : M.mem B C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (cd : M.mem C D) (td : M.TransitiveSet D) (rd : Rd_closed_d D)
    (oa : M.IsOrdinal a) (ab : M.mem a B) (xb : M.mem X B)
    (old : ∀ i, M.mem i a → ∃ y, Si_cert_d B (rc_value_s rd_iter_op_s) (ja_env_l X) i y) :
    ∃ y, Si_cert_d D (rc_value_s rd_iter_op_s) (ja_env_l X) a y := by
  obtain ⟨F,H,hc,cert⟩ := gh_club_prefix_cert Z rd_iter_op_s tc rc bc tb rb oa ab xb
    (rd_iter_op_unique_l K X) old
  obtain ⟨y,h⟩ := gh_club_rd_operation Z td rd cd tc rc (tc B bc X xb) (tc H hc F cert.graph)
  exact ⟨y,rc_local_extend_l K rd td cert (td C cd H hc) h⟩

set_predicate GhNestedSpan / ghNestedSpan_m (S κ B n) in M :=
  ⟪∃ z ∈ κ, ∀ i ∈ n, GhClubFit[(rc_value_s rd_iter_op_s)] (S,B,i,z)⟫

variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal κ) (tr : M.TransitiveSet S)
    (wb : M.mem w b) (bk : M.mem b κ) (jb : Relative.Ja_value_d S b B)

include Z hw lim tr wb bk jb in
theorem gh_nested_span_step (mw : M.mem m w) (nm : M.SuccessorOf n m)
    (prev : GhNestedSpan (M:=M) S κ B m) : GhNestedSpan (M:=M) S κ B n := by
  obtain ⟨z,zk,old⟩ := prev
  obtain ⟨d,dk,bd,zd,D,jd,td,rd,ord⟩ := gh_nested_larger Z lim tr bk zk
  obtain ⟨e,ek,de,_,E,je,te,re,_⟩ := gh_nested_larger Z lim tr dk dk
  obtain ⟨l,lk,el,_,L,jl,tl,rl,_⟩ := gh_nested_larger Z lim tr ek ek
  have od := lim.1.mem dk
  have wd := od.transitive b bd w wb
  have md := ord _ (od.transitive w wd m mw)
  have sub := ja_mono_l S P₀ (od.transitive b bd) jb jd
  have de' := ja_mem_l S P₀ de jd je
  have el' := ja_mem_l S P₀ el je jl
  have earlier (x : M.Domain) (xb : M.mem x B) (i : M.Domain) (im : M.mem i m) :
      ∃ y, Si_cert_d D (rc_value_s rd_iter_op_s) (ja_env_l x) i y := by
    obtain ⟨U,ju,hit⟩ := old i im
    obtain ⟨y,h⟩ := hit x xb
    exact ⟨y,gh_club_cert_mono (ja_mono_l S P₀ (od.transitive z zd) ju jd) h⟩
  refine ⟨l,lk,fun i hi => ⟨L,jl,fun x xb => ?_⟩⟩
  rcases (nm i).mp hi with im|eq
  · obtain ⟨y,h⟩ := earlier x xb i im
    exact ⟨y,gh_club_cert_mono (tl D (tl E el' D de')) h⟩
  obtain rfl := Z.1.eq_of_same_members _ _ eq
  exact gh_nested_rd_next Z td rd de' te re el' tl rl ((hw.isOrdinal K).mem mw) md (sub x xb) (earlier x xb)

include Z hw lim tr wb bk jb in
theorem gh_nested_finite_span (nw : M.mem n w) : GhNestedSpan (M:=M) S κ B n := by
  obtainₛ V,cut := ⟪i ∈ w | ¬ GhNestedSpan(S,κ,B,i)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨i,iv,first⟩ := KP.mem_minimal_exists_d K ⟨n,(cut n).mpr ⟨nw,no⟩⟩
  obtain ⟨iw,miss⟩ := (cut i).mp iv
  apply miss
  rcases Internal.omega_cases_l K hw iw with empty|⟨m,mw,im⟩
  · exact ⟨b,bk,fun j ji => (empty j ji).elim⟩
  exact gh_nested_span_step Z hw lim tr wb bk jb mw im
    (Classical.byContradiction fun h => first m ((cut m).mpr ⟨mw,h⟩) im.predecessor_mem)

/- All internally finite stages, including the nonstandard ones, are
certified below the specified limit. -/
include Z hw lim tr wb bk jb in
theorem gh_nested_all_finite (jc : Relative.Ja_value_d S κ C) (xb : M.mem X B) :
    ∀ i, M.mem i w → ∃ y, Si_cert_d C (rc_value_s rd_iter_op_s) (ja_env_l X) i y := by
  intro i iw
  obtain ⟨n,nw,ni⟩ := (hw.isLimitOrdinal K).2.2 i iw
  obtain ⟨z,zk,h⟩ := gh_nested_finite_span Z hw lim tr wb bk jb nw
  obtain ⟨D,jd,hit⟩ := h i ni
  obtain ⟨y,r⟩ := hit X xb
  exact ⟨y,gh_club_cert_mono (ja_mono_l S P₀ (lim.1.transitive z zk) jd jc) r⟩

#print axioms gh_nested_larger
#print axioms gh_nested_rd_next
#print axioms gh_nested_finite_span
#print axioms gh_nested_all_finite
end UltimateL.Intro.RankMarker
