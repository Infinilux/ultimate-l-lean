import ColumnSolovayLevel

/-! Minimize actual good Jensen height within Θ. The selected carrier
is real-surjected because it is an initial sublayer of the already
constructed real-surjected reflected layer. No external least-height
choice or ambient well-foundedness is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem subset_surj {R B T H s : M.Domain} (sub : M.MemberSubset T B)
    (st : M.mem s T) (fn : M.IsSetFunctionFromTo J H R B)
    (onto : M.IsSetSurjectiveOnto J H R B) :
    ∃ F, M.IsSetFunctionFromTo J F R T ∧ M.IsSetSurjectiveOnto J F R T := by
  obtainₛ (point) F,ff,read := ⟪a ∈ R ↦ y ∈ T |
    (y ∈ T ∧ rd_entry0_sat_l(a,y,H)) ∨ ((∀ v ∈ T, ¬ rd_entry0_sat_l(a,v,H)) ∧ y=s)⟫ using J
  case value =>
    intro a ar
    obtain ⟨y,_,ay⟩ := fn.2.2 a ar
    by_cases yt : M.mem y T
    · refine ⟨y,yt,.inl ⟨yt,ay⟩,?_⟩
      rintro v (⟨_,av⟩|⟨no,_⟩)
      · exact fn.1.2 a y v ay av
      · exact (no y yt ay).elim
    · have no v (vt : M.mem v T) (av : Rd_entry_d a v H) : False :=
        yt (fn.1.2 a v y av ay ▸ vt)
      refine ⟨s,st,.inr ⟨no,rfl⟩,?_⟩
      rintro v (⟨vt,av⟩|⟨_,eq⟩)
      · exact (no v vt av).elim
      · exact eq.symm
  refine ⟨F,ff,?_⟩
  intro y yt
  obtain ⟨a,ar,ay⟩ := onto y (sub y yt)
  exact ⟨a,ar,(read a y).mpr ⟨ar,.inl ⟨yt,ay⟩⟩⟩

set_option maxHeartbeats 1800000 in
theorem least_good_layer {w R θ e S x f g E : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (er : M.MemberSubset e R) (seed : Seed (M:=M) e R S)
    (all : ∀ y, La_d S y) (od : Od_d x) (xr : M.mem x R)
    (fr : M.mem f R) (gr : M.mem g R) (ψ : Rt_form_m 3)
    (sub : M.MemberSubset E R) (hit : Rt_truth_d E R ψ (fun i => [x,f,g].get i)) :
    ∃ p a T F, M.mem p R ∧ M.mem a θ ∧ Ja_d (M:=M) S a T ∧
      M.TransitiveSet T ∧ M.IsSetFunctionFromTo J F R T ∧ M.IsSetSurjectiveOnto J F R T ∧
      Local ψ S T (env e R x f g p S) ∧
      ∀ b, M.mem b a → ∀ V, Relative.Ja_value_d S b V → ¬ Local ψ S V (env e R x f g p S) := by
  obtain ⟨p,pr,goodFull⟩ := ambient_good Z real er seed all od ψ sub hit
  let ρ := env e R x f g p S
  have ee : M.mem e S := by
    obtain ⟨a,pa,tc⟩ := seed
    exact tc.1 a tc.2.1 e ((pa e).mpr (.inl rfl))
  have rs : M.mem R S := by
    obtain ⟨a,pa,tc⟩ := seed
    exact tc.1 a tc.2.1 R ((pa R).mpr (.inr rfl))
  have vs : ∀ i, M.mem (ρ.bound i) S := Fin.cases ee (Fin.cases rs
    (Fin.cases (seed.transitive R rs x xr) (Fin.cases (seed.transitive R rs f fr)
      (Fin.cases (seed.transitive R rs g gr) (Fin.cases (seed.transitive R rs p pr) (fun i => i.elim0))))))
  obtain ⟨b,B,H,bt,blev,trB,hf,ho,bs,brdy,bv,bgood⟩ :=
    gh_ready_tuple_reflection Z real th er seed all ρ.bound vs (good ψ) (good_closed ψ)
  have lB : Local ψ S B ρ :=
    (local_read Z ψ ρ trB vs).mpr ⟨bs,brdy,bgood.mpr goodFull⟩
  let s : UnarySchema 7 := ⟨closedₛ[level_closed ψ] level ψ⟩
  obtain ⟨D,read⟩ := ZF.separates_l Z s (levelEnv S ρ) θ
  have dval a : M.mem a D ↔ M.mem a θ ∧ M.IsOrdinal a ∧
      ∃ Y, Relative.Ja_value_d S a Y ∧ Local ψ S Y ρ := by
    rw [read a]
    rw [show s.denote (levelEnv S ρ) a ↔ Formula.satisfies ((levelEnv S ρ).push a) (level ψ) from UnarySchema.read_open (level ψ) (level_closed ψ) (levelEnv S ρ) a]
    exact and_congr_right fun _ =>
      (level_read ψ S ρ a).trans (and_congr_left fun _ => KP.ord0_sat_l K _ _)
  obtain ⟨a,ad,min⟩ := KP.mem_minimal_exists_d K ⟨b,(dval b).mpr ⟨bt,blev.1,B,blev.2,lB⟩⟩
  obtain ⟨ath,oa,T,lev,hlocal⟩ := (dval a).mp ad
  have amin i (ia : M.mem i a) V (iv : Relative.Ja_value_d S i V) : ¬ Local ψ S V ρ :=
    fun hl => min i ((dval i).mpr ⟨th.1.transitive a ath i ia,oa.mem ia,V,iv,hl⟩) ia
  have trT := Relative.ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev
  have ab : M.MemberSubset a b := by
    rcases KP.ordinal_trichotomy_l K oa blev.1 with eq|lt|gt
    · exact eq ▸ (fun _ => id)
    · exact blev.1.transitive a lt
    · exact (amin b gt B blev.2 lB).elim
  have tb := Relative.ja_mono_l S (ZF.models_kpi_l Z) ab lev blev.2
  obtain ⟨st,_,_⟩ := (local_read Z ψ ρ trT vs).mp hlocal
  obtain ⟨F,fn,onto⟩ := subset_surj Z tb st hf ho
  exact ⟨p,a,T,F,pr,ath,⟨oa,lev⟩,trT,fn,onto,hlocal,amin⟩

#print axioms subset_surj
#print axioms least_good_layer
end EmptyBasis
end UltimateL.Intro.RankMarker
