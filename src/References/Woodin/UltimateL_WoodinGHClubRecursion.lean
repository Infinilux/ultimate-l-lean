import UltimateL_WoodinGHClubUniform

/-! Close the uniform estimate under actual single-valued Σ₁ recursion by
internal minimality, including nonstandard indices. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable (φ : S1_binary 1)
    (unique : ∀ T f y z : M.Domain, φ.schema.denote (ja_env_l T) f y → φ.schema.denote (ja_env_l T) f z → y = z)

variable (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (tr : M.TransitiveSet S)

    (spread : GhClubSpreads φ S κ)

include hw wk reg tr unique spread in
theorem gh_club_rec_step (ak : M.mem a κ) (bk : M.mem b κ) (jb : Relative.Ja_value_d S b B)
    (old : ∀ i, M.mem i a → GhClubGood (rc_value_s φ) S κ B i) :
    GhClubGood (rc_value_s φ) S κ B a := by
  have ok := reg.isCardinal.1
  obtain ⟨d,dk,D,jd,td,rd,ad,bd,prev⟩ := gh_club_uniform Z (rc_value_s φ) hw wk reg tr ak bk jb old
  obtain ⟨e,ek,de,_,E,je,te,re,_⟩ := gh_club_larger Z hw wk reg tr dk dk
  have dE := ja_mem_l S P₀ de jd je
  obtain ⟨l,lk,L,jl,run⟩ := spread e ek E je
  obtain ⟨z,zk,ez,lz,U,ju,tu,ru,_⟩ := gh_club_larger Z hw wk reg tr ek lk
  have eu := ja_mono_l S P₀ ((ok.mem zk).transitive e ez) je ju
  have lu := ja_mono_l S P₀ ((ok.mem zk).transitive l lz) jl ju
  refine ⟨z,zk,U,ju,?_⟩
  intro T tb
  have tD := bd T tb
  obtain ⟨F,H,he,cert⟩ := gh_club_prefix_cert Z φ te re dE td rd (ok.mem ak) ad tD
    (unique T) (prev T tb)
  obtain ⟨y,op⟩ := run T (te D dE T tD) F (te H he F cert.graph)
  exact ⟨y,rc_local_extend_l K ru tu cert (eu H he) (gh_club_cert_mono lu op)⟩

include hw wk reg tr unique spread in
theorem gh_club_recursion (ak : M.mem a κ) (bk : M.mem b κ) (jb : Relative.Ja_value_d S b B) :
    GhClubGood (rc_value_s φ) S κ B a := by
  obtainₛ X,cut := ⟪i ∈ κ | ¬ GhClubGood[(rc_value_s φ)] (S,κ,B,i)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ix,first⟩ := KP.mem_minimal_exists_d K ⟨a,(cut a).mpr ⟨ak,no⟩⟩
  obtain ⟨ik,miss⟩ := (cut i).mp ix
  apply miss
  apply gh_club_rec_step Z φ unique hw wk reg tr spread ik bk jb
  intro j ji
  exact Classical.byContradiction fun h =>
    first j ((cut j).mpr ⟨reg.isCardinal.1.transitive i ik j ji,h⟩) ji

#print axioms gh_club_rec_step
#print axioms gh_club_recursion
end UltimateL.Intro.RankMarker
