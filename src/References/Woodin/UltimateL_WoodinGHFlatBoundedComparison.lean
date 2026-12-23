import UltimateL_WoodinGHFlatFiniteEvaluation
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G : M.Domain}

/- Encode the domain on the diagonal, genuine membership elsewhere.
All bounds use exactly the same coding, without a choice of local charts. -/
set_predicate GhFlatCompare / ghFlatCompare_m (w R z f g S F B C p q) in M :=
  ⟪∃ x y, GhFlatHit(w,R,z,f,g,S,F,B,C,p,x) ∧ GhFlatHit(w,R,z,f,g,S,F,B,C,q,y) ∧
    (GhEqual(p,q) ∨ x ∈ y)⟫

include real ad dc th in
set_option maxHeartbeats 1400000 in
theorem gh_flat_comparison_pc (table : GhFlatTable (M:=M) w R z f g S F B C D)
    (chart : GhNativeAt Z w R θ f g U H)
    (sub : ∀ p x, Rd_entry_d p x D → M.mem x U)
    (matchpc : GhBinaryTest Z w R θ (GhChartMatch (M:=M) D H)) :
    GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g S F B C) := by
  obtain ⟨E,Q,pres,wc,rd,edge,_⟩ := gh_nativeAt_parts Z chart
  have ep : GhBinaryTest Z w R θ (fun p q => Rd_entry_d p q Q) :=
    @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro a b na nb
  let t u v p q := GhChartMatch (M:=M) D H u p ∧ GhChartMatch (M:=M) D H v q ∧
    (u = v ∨ Rd_entry_d p q Q)
  have proj : GhPointclass Z w R θ (fun i => ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧ t (a i) (b i) p q) := by
    refine gh_pc_ex Z real ad dc th co (body := fun x p => ∃ q, M.mem q R ∧ t (a x) (b x) p q) ?_
    refine gh_pc_ex Z real ad dc th co (body := fun x q => t (a (l x)) (b (l x)) (r x) q) ?_
    have rp := gh_real_comp Z real co.2.1 co.1
    have ll := gh_real_comp Z real co.1 co.1
    have aa := gh_real_comp Z real na ll
    have bb := gh_real_comp Z real nb ll
    exact gh_pc_and Z real ad dc th (matchpc aa rp)
      (gh_pc_and Z real ad dc th (matchpc bb co.2.1) (gh_pc_or Z real ad dc th
        (gh_pc_eq Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) aa bb) (ep rp co.2.1)))
  apply gh_pc_congr Z proj
  intro i _
  constructor
  · rintro ⟨p,_,q,_,⟨x,ax,px⟩,⟨y,by',qy⟩,rel⟩
    exact ⟨x,y,(table _ _).mp ax,(table _ _).mp by',rel.imp_right (edge p q x y px qy).mp⟩
  · rintro ⟨x,y,hx,hy,rel⟩
    have ax := (table _ _).mpr hx
    have by' := (table _ _).mpr hy
    obtain ⟨p,pr,px⟩ := wc.onto x (sub _ _ ax)
    obtain ⟨q,qr,qy⟩ := wc.onto y (sub _ _ by')
    exact ⟨p,pr,q,qr,⟨x,ax,px⟩,⟨y,by',qy⟩,rel.imp_right (edge p q x y px qy).mpr⟩

include real ad dc th idx in
set_option maxHeartbeats 1600000 in
theorem gh_flat_countable_comparison
    (hΩ : M.IsHartogsNumber J Ω w) (level : Ja_d (M:=M) S Ω C)
    (ez : ∀ v, ¬ M.mem v z) (zw : M.mem z w) (zero : Ja_d (M:=M) S z S)
    (seed : GhNativeAt Z w R θ f g S F)
    (bo : M.mem B Ω) (union : GhUnionClosed Z w R θ B) :
    GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g S F B C) := by
  let zk := ZF.models_kpi_l Z
  obtain ⟨a,ao,ba⟩ := (co_hartogs_omega_limit_l K real.1 hΩ).2.2 B bo
  have oa := hΩ.1.mem ao
  have za : M.mem z a := by
    rcases KP.ordinal_trichotomy_l K zero.1 oa with eq|lt|gt
    · subst a; exact (ez _ ba).elim
    · exact lt
    · exact (ez _ gt).elim
  obtain ⟨H,⟨U,ul,chart⟩,lift⟩ := gh_all_internally_countable_jensen Z real ad dc th idx oa
    ((hΩ.2 a oa).mp ao) z za F ⟨S,zero.2,seed⟩
  have uc := Relative.ja_mono_l S zk (hΩ.1.transitive a ao) ul level.2
  have su := Relative.ja_mono_l S zk (oa.transitive z za) zero.2 ul
  have stage i X (ib : M.mem i B) (ix : Relative.Ja_value_d S i X) :=
    Relative.ja_mem_l S zk (oa.transitive B ba i ib) ix ul
  obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z seed
  obtain ⟨D,table⟩ := gh_flat_table_exists Z w R z f g S F B C
  have sub := gh_flat_local_range Z table (gh_flat_closed_stage Z ⟨oa,ul⟩ ⟨B,ba⟩)
    (fun t x tx => su x (wc.function.bound_l tx).2) stage
  have leaf : GhBinaryTest Z w R θ (fun p q => ∃ X,
      GhJensenLeaf (M:=M) w z f g S B p X ∧ Rd_entry_d q X H) := by
    intro u v un vn
    exact gh_jensen_leaf_chart Z real ad dc th idx ez zw hΩ (hΩ.1.transitive B bo) union chart stage un vn
  intro u v un vn
  exact gh_flat_comparison_pc Z real ad dc th table chart sub
    (fun a b => gh_flat_local_match Z real ad dc th idx ez table chart uc lift @leaf sub a b) un vn

#print axioms gh_flat_comparison_pc
#print axioms gh_flat_countable_comparison
end UltimateL.Intro.RankMarker
