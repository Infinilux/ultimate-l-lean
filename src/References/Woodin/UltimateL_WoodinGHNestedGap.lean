import UltimateL_WoodinGHNestedFinite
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

/- A single internal omega gap (e<κ, κ limit) fits every finite
rudimentary computation. Two further closed stages certify the omega step
and its composite with the adjoin operation. -/
include Z in
theorem gh_nested_omega_gap (hw : M.IsOmega w) (tr : M.TransitiveSet S)
    (lim : M.IsLimitOrdinal κ) (we : M.mem w e) (ek : M.mem e κ)
    (je : Relative.Ja_value_d S e E) (te : M.TransitiveSet E) (re : Rd_closed_d E)
    (jc : Relative.Ja_value_d S κ C)
    (cd : M.mem C D) (td : M.TransitiveSet D) (rd : Rd_closed_d D)
    (dl : M.mem D L) (tl : M.TransitiveSet L) (rl : Rd_closed_d L)
    (ρ : Env M 0) (xe : M.mem X E) : ∃ y, Si_cert_d L jh_step_s ρ X y := by
  have tc := ja_transitive_l S P₀ tr jc
  have rc := plain_jensen_limit_rud Z lim ⟨lim.1,jc⟩
  have ec := ja_mem_l S P₀ ek je jc
  have el := tl D dl E (td C cd E ec)
  have wc := ja_ordinal_subset_l P₀ tr lim.1 jc w (lim.1.transitive e ek w we)
  obtain ⟨H,he,ins⟩ := gh_club_adjoin Z ρ el te re xe
  obtain ⟨Y,cert⟩ := gh_nested_rd_next Z tc rc cd td rd dl tl rl (hw.isOrdinal K) wc (tc E ec H he)
    (gh_nested_all_finite Z hw lim tr we ek je jc he)
  exact ⟨Y,si_comp_l K rl ins (gh_club_closure Z hw ρ cert)⟩

/- From E below κ to a uniform upper stage strictly below β, for
the exact ja_op_s schema (not just the semantic level). -/
include Z in
set_option maxHeartbeats 1500000 in
theorem gh_nested_ja_gap (hw : M.IsOmega w) (tr : M.TransitiveSet S)
    (lim : M.IsLimitOrdinal κ) (we : M.mem w e) (ek : M.mem e κ)
    (je : Relative.Ja_value_d S e E) (te : M.TransitiveSet E) (re : Rd_closed_d E)
    (top : M.IsLimitOrdinal β) (kb : M.mem κ β) :
    ∃ U, M.mem E U ∧ M.TransitiveSet U ∧ Rd_closed_d U ∧
      (∃ u, M.mem u β ∧ Relative.Ja_value_d S u U) ∧
      ∀ T, M.mem T E → ∀ F, M.mem F E → ∃ y, Si_cert_d U ja_op_s (ja_env_l T) F y := by
  obtain ⟨C,jc⟩ := ja_value_exists_l S P₀ κ
  obtain ⟨d,db,kd,_,D,jd,td,rd,_⟩ := gh_nested_larger Z top tr kb kb
  obtain ⟨l,lb,dl,_,L,jl,tl,rl,_⟩ := gh_nested_larger Z top tr db db
  obtain ⟨v,vb,lv,_,V,jv,tv,rv,_⟩ := gh_nested_larger Z top tr lb lb
  obtain ⟨u,ub,vu,_,U,ju,tu,ru,_⟩ := gh_nested_larger Z top tr vb vb
  have cd := ja_mem_l S P₀ kd jc jd
  have dl' := ja_mem_l S P₀ dl jd jl
  have lv' := ja_mem_l S P₀ lv jl jv
  have vu' := ja_mem_l S P₀ vu jv ju
  have el := tl D dl' E (td C cd E (ja_mem_l S P₀ ek je jc))
  have ev := tv L lv' E el
  refine ⟨U,tu V vu' E ev,tu,ru,⟨u,ub,ju⟩,fun T tE F fE => ?_⟩
  let ρ : Env M 0 := ⟨Fin.elim0,(ja_env_l T).free⟩
  obtain ⟨Y,h⟩ := gh_club_jh_op Z tv rv lv' tl (tl E el) te re fE ρ
    (fun x xe => gh_nested_omega_gap Z hw tr lim we ek je te re jc cd td rd dl' tl rl ρ xe)
  exact gh_club_ja_join Z tu ru vu' tv rv (tv E ev T tE) (gh_club_ja_core (ja_env_l T) h)

/- Carry all previous certificates in the lower layer, then use a single
intermediate limit and the room above it. No regularity or choice. -/
include Z in
set_option maxHeartbeats 1100000 in
theorem gh_nested_across (hw : M.IsOmega w) (tr : M.TransitiveSet S)
    (low : M.IsLimitOrdinal d) (wd : M.mem w d) (jd : Relative.Ja_value_d S d D)
    (mid : M.IsLimitOrdinal κ) (dk : M.mem d κ)
    (top : M.IsLimitOrdinal β) (kb : M.mem κ β)
    (oa : M.IsOrdinal a) (ad : M.mem a d) (bd : M.MemberSubset B D)
    (old : ∀ i, M.mem i a → GhClubFit (rc_value_s ja_op_s) S B i d) :
    GhClubFit (rc_value_s ja_op_s) S B a β := by
  obtain ⟨E₀,je₀⟩ := ja_value_exists_l S P₀ β
  obtain ⟨e,ek,de,_,E,je,te,re,_⟩ := gh_nested_larger Z mid tr dk dk
  have td := ja_transitive_l S P₀ tr jd
  have rd := plain_jensen_limit_rud Z low ⟨low.1,jd⟩
  have de' := ja_mem_l S P₀ de jd je
  have we := (mid.1.mem ek).transitive _ de _ wd
  obtain ⟨U,eu,tu,ru,⟨u,ub,ju⟩,run⟩ := gh_nested_ja_gap Z hw tr mid we ek je te re top kb
  have sub := ja_mono_l S P₀ (top.1.transitive u ub) ju je₀
  refine ⟨E₀,je₀,fun T tb => ?_⟩
  have tD := bd T tb
  obtain ⟨F,H,he,cert⟩ := gh_club_prefix_cert Z ja_op_s te re de' td rd oa
    (ja_ordinal_subset_l P₀ tr low.1 jd a ad) tD (ja_op_unique_l P₀ (ja_env_l T))
    (fun i ia => by
      obtain ⟨Y,jy,hit⟩ := old i ia
      obtain rfl := ja_value_unique_l S P₀ jy jd
      exact hit T tb)
  obtain ⟨y,op⟩ := run T (te D de' T tD) F (te H he F cert.graph)
  exact ⟨y,gh_club_cert_mono sub (rc_local_extend_l K ru tu cert (tu E eu H he) op)⟩

#print axioms gh_nested_omega_gap
#print axioms gh_nested_ja_gap
#print axioms gh_nested_across
end UltimateL.Intro.RankMarker
