import UltimateL_WoodinSteelGluedSeedCandidate
/-! Positive soundness for the actual Woodin window. The seed family
is common to the pre-forcing rank and the post-forcing candidates. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u v z
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The ground data used for positivity. No hypothesis mentions
measure completeness in a generic extension or refutation of checks. -/
structure PositiveWindow (w H Q T P Q' T' W F i : M.Domain) : Prop where
  univalent : ∀ a u v, Rd_entry_d a u F → Rd_entry_d a v F → u = v
  map_univalent : ∀ a u v, Rd_entry_d a u i → Rd_entry_d a v i → u = v
  positive : ∀ f, Fn0_d w H f → ∃ t, Rq_thread_complete_d w P t ∧
    ∀ n v, M.mem n w → SeedAt (M:=M) H F i f n v → Rd_entry_d n v t
  local_nodes : ∀ l s a b, M.mem l w → Fn0_d l w s → Fn0_d l H a → Fn0_d l Q b → M.mem b T → Td_zip_d s a b →
    ∃ t, Fn0_d l W t ∧ TypedCandidate (M:=M) w P Q' T' s t ∧ ∀ n v, Rd_entry_d n v t → SeedAt (M:=M) H F i a n v

include Z in
/-- From one *actual* closed strength graph and its twice-tagged tree,
produce the common family before the real, outer model or any chart.
The positive graph is tied to the actual image i(Tκ). -/
theorem steel_actual_positive_window {w δ κ L X R A V Y S B i κ' H Q T Qκ Tκ Q' T' U pool D : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (rL : V_d I L V) (limL : M.IsLimitOrdinal L) (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (tags : ∀ r p, M.mem r V → KPair_d M r w p → (M.mem r B ↔ ColumnNode (M:=M) w δ Q T p))
    (wH : M.mem w H) (HL : M.mem H L) (Lδ : M.mem L δ) (κL : M.mem κ L)
    (upper : M.IsCartesianProduct I Q w δ) (words : Fseq_space_d I w Q D) (tree : Tree_d D T)
    (small : M.IsCartesianProduct I Qκ w κ)
    (cut : ∀ m t, M.mem m w → Fn0_d m Qκ t → (M.mem t Tκ ↔ M.mem t T))
    (iQ : Rd_entry_d Qκ Q' i) (iT : Rd_entry_d Tκ T' i)
    (good : CompletePool (M:=M) w κ pool)
    (pointwise : ∀ b, M.mem b U ↔ ∃ a, M.mem a pool ∧ Rd_entry_d a b i) :
    ∃ F, PositiveWindow (M:=M) w H Q T κ' Q' T' U F i := by
  let hZF := Z
  let K := ZF.modelsKP Z
  have Hk : M.MemberSubset H κ' := fun a ah => strong.above a (limL.1.transitive H HL a ah)
  obtain ⟨D₀,sF⟩ := ZF.fseq_space_exists_l I Z hw H
  have Hmem := ZF.v_ordinal_mem_l I Z rL HL
  have wL := limL.1.transitive H HL w wH
  have wmem := ZF.v_ordinal_mem_l I Z rL wL
  have Dmem := ZF.v_fseq_mem_l I Z rL limL hw wmem Hmem sF
  have sub : M.MemberSubset D₀ Y := fun a ad => strong.cover a (v_transitive_l I rL D₀ Dmem a ad)
  have κδ := lim.1.transitive L Lδ κ κL
  have wδ := lim.1.transitive L Lδ w wL
  have pX := complete_pool_rank Z hw wδ lim rank κδ good
  obtain ⟨F,fam⟩ := es_family_exists_l I Z hw sF i κ
  have im := strong.models
  obtain ⟨_,_,_,_,em,_,_⟩ := im
  refine ⟨F,fam.1.2,em.1.1.1.2,?_,?_⟩
  · intro f ff
    obtainₛ G,allF := ⟪w ⟶ H⟫ using I
    have gmem := ZF.v_function_space_mem_l I Z rL limL Hmem ((limL.1.mem HL).transitive.memberSubset wH) allF
    obtain ⟨U₀,ran⟩ := ZF.exists_range_of_setFunction Z I fam.1 fam.2.1
    have into : M.MemberSubset U₀ pool := by
      intro u uU
      obtain ⟨a,au⟩ := (ran u).mp uU
      obtain ⟨n,D₁,fa,ws,_,ul,cp⟩ := es_family_ultra_l I Z hw rank lim strong.embedding strong.transitive
        strong.critical Hk sF sub fam au
      obtain ⟨m,mw,fma⟩ := (sF a).mp ((fam.2.2 a u).mp au).1
      have eq := fa.domain_eq_l Z.1 (fn0_of_function_l K fma)
      exact (good u).mpr ⟨n,D₁,eq.symm ▸ mw,ws,ul,cp⟩
    obtain ⟨t,ft,rows,_,cc⟩ := tower_along_branch Z hw rank lim strong.embedding strong.transitive
      strong.critical Hk sF sub allF (strong.cover _ gmem) fam ran ff
    have ft₀ := ft.mono_target_l into
    obtain ⟨t',it,cc'⟩ := steel_window_moves_complete_tower Z hw rank lim strong pX ft₀ cc
    obtain ⟨read,_⟩ := steel_window_tower_rows Z hw rank strong pX ft₀ it
    refine ⟨t',cc',?_⟩
    rintro n v nw ⟨a,u,fa,af,au,uv⟩
    exact (read n v).mpr ⟨u,(rows n u).mpr ⟨nw,a,fa,af,au⟩,uv⟩
  · intro l s a b lw fs fa fb bt zz
    obtainₛ QH,lower := ⟪w × H⟫ using I
    obtain ⟨b',fb',zz'⟩ := td_zip_exists_l Z lower fs fa
    have eq := (fn0_function_l K fb).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K fb').1.1
      (fun n p => (zz n p).trans (zz' n p).symm)
    have smallf : Fn0_d l QH b := eq.symm ▸ fb'
    obtain ⟨t,ft,cand,rows,typed⟩ := steel_ordinary_finite_candidate Z hw rank lim rL limL strong tags
      wH HL Lδ κL upper lower small words tree cut sF fam good lw fs fa smallf bt zz
    obtain ⟨t',_,moved,ca,read⟩ := steel_window_finite_candidate_image Z hw rank lim strong lw fs pX ft
      iQ iT pointwise ⟨cand,typed⟩
    refine ⟨t',moved,ca,?_⟩
    intro n v nv
    obtain ⟨u,nu,uv⟩ := (read n v).mp nv
    obtain ⟨_,d,fd,da,du⟩ := (rows n u).mp nu
    exact ⟨d,u,fd,da,du,uv⟩

variable {D : Structure.{v}} (CD : D.Models ZFC) (j : FullMap M D)
    {N : Structure.{z}} (CN : N.Models ZFC) (d : FullMap D N)
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "WN" => ZFC.models_zf_l CN
local_alias "J" => kp_pair_l (ZF.modelsKP WN)

include Z CD CN in
/-- A genuine ordinary bounded branch in the outer model excludes the
actual mixed negative assignment for that real. The outer model counts
the *entire pointwise pool*; the native model's elementary full pool can
be bigger. Neither the real nor its seed branch is assumed old. -/
theorem steel_positive_window_disjoint {w P Q T U₀ θ C J₀ Λ : M.Domain}
    {H bigQ bigT F i U : D.Domain} {idx L x f ℓ : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ a, M.mem a P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J₀)
    (win : PositiveWindow (M:=D) (j.map w) H bigQ bigT (j.map P) (j.map Q) (j.map T) U F i)
    (subset : D.MemberSubset U (j.map U₀))
    (words : Fseq_space_d J (d.map (j.map w)) (d.map U) L)
    (ix : N.IsSetFunctionFromTo J idx L (d.map (j.map w)))
    (branch : Through (M:=N) (d.map (j.map w)) (d.map H) (d.map bigQ) (d.map bigT) x f)
    (fl : Fn0_d (d.map (j.map w)) (d.map (j.map Λ)) ℓ) :
    ¬ Rq_checks_d (d.map (j.map w)) (d.map (j.map P)) (d.map (j.map Q)) (d.map (j.map T))
      (d.map U) idx (d.map (j.map θ)) (d.map (j.map J₀)) (d.map (j.map w)) x ℓ := by
  have wd := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZD) hw
  obtain ⟨a,aP⟩ := inh
  obtain ⟨t,ft,cand,seed⟩ := steel_glue_new_seed_candidate ZD WN d wd ⟨j.map a,j.mem.mpr aP⟩
    win.univalent win.map_univalent win.local_nodes branch
  exact steel_checks_exclude_seed_candidate Z CN CD j d hw ⟨a,aP⟩ chart win.positive
    ((image_subset_iff_l d.map d.inj d.full).mpr subset) branch.1 words ix branch.2.1 fl ft seed cand

#print axioms steel_actual_positive_window
#print axioms steel_positive_window_disjoint
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
