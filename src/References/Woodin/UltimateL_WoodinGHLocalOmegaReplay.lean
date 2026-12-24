import UltimateL_WoodinGHLocalNameStorage
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! Deterministic, bounded chart construction below a limit of uncountable
internal cofinality. ZF builds one internal omega sequence and bounds the
true Jensen supports of its individual values. The actual sequence is
then read by bounded search for *internal* finite prefixes; it is not
imported from ZF merely because each value belongs to X. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z

include Z in
/-- Any internally coded omega sequence of ordinals below β has a strict
bound below β if the latter has no internally cofinal omega sequence. -/
theorem gh_local_omega_ordinal_bound {w β F : M.Domain} (hw : M.IsOmega w)
    (lim : M.IsLimitOrdinal β) (cf : ¬ M.IsCofinality J w β)
    (fn : M.IsSetFunctionFromTo J F w β) :
    ∃ b, M.mem b β ∧ ∀ i a, Rd_entry_d i a F → M.mem a b := by
  obtainₛ R,r := ⟪ranₛ(F)⟫
  have onto : M.IsSetSurjectiveOnto J F w R := by
    intro y yr
    obtain ⟨i,iy⟩ := (r y).mp yr
    exact ⟨i,fn.input_mem_of_pairMember iy,iy⟩
  have stepR : M.IsSetFunctionFromTo J F w R :=
    ⟨fn.1,fn.2.1,fun i iw => (fn.2.2 i iw).imp fun y hy => ⟨(r y).mpr ⟨i,hy.2⟩,hy.2⟩⟩
  obtain ⟨id,idf,_⟩ := ZF.exists_identityBijection Z J w
  have le : M.CardinalLessOrEqual J R w := ZF.ordinal_image_bound_l J Z (hw.isOrdinal K)
    ⟨id,idf⟩ stepR onto
  obtainₛ U,un := ⟪⋃R⟫
  have sub : M.MemberSubset R β := fun y yr => ((r y).mp yr).elim fun _ hy => fn.output_mem_of_pairMember hy
  have ub : M.MemberSubset U β := fun a au => ((un a).mp au).elim fun v hv => lim.1.transitive v (sub v hv.1) a hv.2
  have ou : M.IsOrdinal U := KP.ordinal_of_transitive_l K
    (fun a au b ba => ((un a).mp au).elim fun v hv => (un b).mpr
      ⟨v,hv.1,(lim.1.mem (sub v hv.1)).transitive a hv.2 b ba⟩)
    (fun a au => lim.1.mem (ub a au))
  have ne : U ≠ β := by
    intro eq
    exact cf ((ZF.cf_omega_countable_l J Z hw).mpr ⟨R,⟨lim,sub,eq ▸ un⟩,le⟩)
  have uβ : M.mem U β := by
    rcases KP.ordinal_trichotomy_l K ou lim.1 with e|lt|gt
    · exact (ne e).elim
    · exact lt
    · exact (KP.mem_irrefl_d K β (ub β gt)).elim
  obtain ⟨b,suc⟩ := KP.exists_successor K U
  have bβ := gh_native_jensen_index_below Z lim uβ suc
  have bo := KP.successor_isOrdinal K ou suc
  refine ⟨b,bβ,fun i a ia => ?_⟩
  have aU : M.MemberSubset a U := fun v va => (un v).mpr ⟨a,(r a).mpr ⟨i,ia⟩,va⟩
  rcases KP.ordinal_trichotomy_l K (lim.1.mem (fn.output_mem_of_pairMember ia)) ou with eq | lt | gt
  · exact eq.symm ▸ suc.predecessor_mem
  · exact bo.transitive U suc.predecessor_mem a lt
  · exact (KP.mem_irrefl_d K U (aU U gt)).elim

private set_predicate GhLocalRowBirth / ghLocalRowBirth_m (S Q i a) in M :=
  ⟪∃ y V, rd_entry0_sat_l(i,y,Q) ∧ Relative.ja_value_sat_l(S,a,V) ∧ y ∈ V⟫

include Z in
set_option maxHeartbeats 1000000 in
/-- Bounded capture of the *individual values* of an internal omega
chart which are all already in X. Least birth stages are formed in N,
so no countable choice or replacement in X is used. -/
theorem gh_local_omega_jensen_support {w β S X Q V : M.Domain} (hw : M.IsOmega w)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β X) (cf : ¬ M.IsCofinality J w β)
    (fn : M.IsSetFunctionFromTo J Q w V) (all : ∀ i y, Rd_entry_d i y Q → M.mem y X) :
    ∃ b B, M.mem b β ∧ Ja_d S b B ∧ M.mem B X ∧
      ∀ i y, Rd_entry_d i y Q → M.mem y B := by
  obtainₛ (point) F,ff,read := ⟪i ∈ w ↦ a ∈ β |
    a ∈ β ∧ (GhLocalRowBirth(S,Q,i,a) ∧ (∀ b ∈ a, ¬ GhLocalRowBirth(S,Q,i,b)))⟫ using J
  case total =>
    intro i iw
    obtain ⟨y,_,iy⟩ := fn.2.2 i iw
    obtain ⟨a,aβ,T,jt,yt⟩ := (ja_limit_l S K₁ lim lev.2 y).mp (all i y iy)
    obtainₛ D,d := ⟪b ∈ β | GhLocalRowBirth(S,Q,i,b)⟫
    obtain ⟨a',ad,min⟩ := KP.mem_minimal_exists_d K ⟨a,(d a).mpr ⟨aβ,y,T,iy,jt,yt⟩⟩
    have h := (d a').mp ad
    have low b ba (hit : GhLocalRowBirth (M := M) S Q i b) : False :=
      min b ((d b).mpr ⟨lim.1.transitive a' h.1 b ba,hit⟩) ba
    exact ⟨a',h.1,h.2,low⟩
  case unique =>
    intro i _ a b ha hb
    rcases KP.ordinal_trichotomy_l K (lim.1.mem ha.1) (lim.1.mem hb.1) with e|al|bl
    · exact e
    · exact (hb.2.2 a al ha.2.1).elim
    · exact (ha.2.2 b bl hb.2.1).elim
  obtain ⟨b,bβ,bd⟩ := gh_local_omega_ordinal_bound Z hw lim cf ff
  obtain ⟨B,jb⟩ := ja_value_exists_l S K₁ b
  refine ⟨b,B,bβ,⟨lim.1.mem bβ,jb⟩,ja_mem_l S K₁ bβ jb lev.2,?_⟩
  intro i y iy
  obtain ⟨a,_,ia⟩ := ff.2.2 i (fn.input_mem_of_pairMember iy)
  obtain ⟨z,T,iz,ja,zt⟩ := ((read i a).mp ia).2.2.1
  obtain rfl := fn.1.2 i y z iy iz
  exact ja_mono_l S K₁ ((lim.1.mem bβ).transitive.memberSubset (bd i a ia)) ja jb y zt

#print axioms gh_local_omega_ordinal_bound
#print axioms gh_local_omega_jensen_support
end UltimateL.Intro.RankMarker
