import UltimateL_WoodinGHUnionRankRestriction

/-! Rank-cut membership is absolute through a member-full map at corresponding ordinals. Thus an inner model induces a real rank cut at the same height. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable {L₀ : Structure.{0}} (Z₀ : L₀.Models ZF) (e₀ : FullMap L₀ M)
    {v₀ r₀ a₀ b₀ p₀ s₀ y₀ i₀ j₀ g₀ : L₀.Domain}
local_alias "J₀" => kp_pair_l (ZF.modelsKP Z₀)
variable (lo : Baire_d J₀ v₀ r₀) (hi : Baire_d J (e₀.map v₀) (e₀.map r₀))

include Z₀ e₀ in
set_option maxHeartbeats 2800000 in
theorem gh_union_rank_at_image (small : V_d J₀ a₀ b₀) (large : V_d J (e₀.map a₀) V)
    (y : L₀.Domain) : L₀.mem y b₀ ↔ M.mem (e₀.map y) V := by
  obtain ⟨_,X,rx,yx⟩ := ZF.v_cover_l J₀ Z₀ y
  obtain ⟨B,F,h⟩ := vc_complete_l (ZF.modelsKP Z₀) small
  obtain ⟨C,G,k⟩ := vc_complete_l K large
  have tr : M.TransitiveSet (e₀.map X) := by
    intro s sx t ts
    obtain ⟨u,ux,rfl⟩ := (e₀.full X s).mp sx
    obtain ⟨v,vu,rfl⟩ := (e₀.full u t).mp ts
    exact e₀.mem.mpr (v_transitive_l J₀ rx u ux v vu)
  have left : ∀ z, M.mem z (e₀.map X) →
      Vc_d (e₀.map a₀) (e₀.map b₀) (e₀.map B) (e₀.map F) z := by
    intro z zx
    obtain ⟨t,_,rfl⟩ := (e₀.full X z).mp zx
    let ρ : Env L₀ 5 := ⟨fun i => [a₀,b₀,B,F,t].get i,fun _ => a₀⟩
    have sat := (vc_matrix_sat_l (ZF.modelsKP Z₀) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
      (.bound 4)).mpr (h t)
    have up := (delta0_image_l e₀.map e₀.inj e₀.full
      (vc_matrix_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).mp sat
    exact (vc_matrix_sat_l K (image_env_l e₀.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
      (.bound 4)).mp up
  exact e₀.mem.symm.trans (gh_union_local_rank Z tr (e₀.mem.mpr yx) left (fun z _ => k z))

include Z₀ e₀ in
theorem gh_union_pull_rankcut (inner : Im_d e₀.map) (d : RankCut Z) :
    ∃ s : RankCut Z₀, e₀.map s.α = d.α ∧ ∀ y, L₀.mem y s.X ↔ M.mem (e₀.map y) d.X := by
  have ord (a : L₀.Domain) := @KP.kp_ord_image_l _ _ (ZF.modelsKP Z₀) K e₀.map e₀.inj e₀.full a
  have od := v_ordinal_l J d.rank
  obtain ⟨a,ea⟩ := inner.ord _ od
  have oa := (ord a).mpr (ea.symm ▸ od)
  obtain ⟨V,hv⟩ := ZF.v_exists_l J₀ Z₀ oa
  have nd : Nonempty {x // L₀.mem x V} := by
    obtain ⟨x⟩ := d.ne
    obtain ⟨B,F,h⟩ := vc_complete_l K d.rank
    obtain ⟨i,id',_⟩ := (h x.val).2.2.2.mp x.property
    obtain ⟨j,ej⟩ := inner.ord i (od.mem id')
    have ja : L₀.mem j a := e₀.mem.mp (by rw [ea,ej]; exact id')
    exact ⟨⟨j,ZF.v_ordinal_mem_l J₀ Z₀ hv ja⟩⟩
  exact ⟨⟨a,V,hv,nd⟩,ea,gh_union_rank_at_image Z Z₀ e₀ hv (ea.symm ▸ d.rank)⟩

include e₀ in
theorem gh_union_rankcut_map (s : RankCut Z₀) (d : RankCut Z)
    (eq : ∀ y, L₀.mem y s.X ↔ M.mem (e₀.map y) d.X) :
    ∃ j : FullMap (s.model Z₀) (d.model Z), ∀ y, (j.map y).val = e₀.map y.val := by
  let j : (s.model Z₀).Domain → (d.model Z).Domain := fun y => ⟨e₀.map y.val,(eq _).mp y.property⟩
  refine ⟨⟨j,fun _ _ h => Subtype.ext (e₀.inj (congrArg Subtype.val h)),?_⟩,fun _ => rfl⟩
  intro x y
  constructor
  · intro yx
    obtain ⟨z,zx,zy⟩ := (e₀.full x.val y.val).mp yx
    exact ⟨⟨z,v_transitive_l J₀ s.rank _ x.property _ zx⟩,zx,Subtype.ext zy⟩
  rintro ⟨z,zx,rfl⟩
  exact e₀.mem.mpr zx

#print axioms gh_union_rank_at_image
#print axioms gh_union_pull_rankcut
#print axioms gh_union_rankcut_map
end UltimateL.Intro.RankMarker
