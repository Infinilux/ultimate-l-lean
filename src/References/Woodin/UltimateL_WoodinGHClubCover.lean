import UltimateL_WoodinGHClubPrefix

/-! Recover the restrictions of the exact prefix from the local certificates.
This gives a new certificate without invoking collection in the small model. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable (φ : S1_binary 1)

include Z in
theorem gh_club_prefix_cert (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (bc : M.mem B C) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (oa : M.IsOrdinal a) (ab : M.mem a B) (ut : M.mem T B)
    (single : ∀ f y z, φ.schema.denote (ja_env_l T) f y → φ.schema.denote (ja_env_l T) f z → y = z)
    (old : ∀ i, M.mem i a → ∃ y, Si_cert_d B (rc_value_s φ) (ja_env_l T) i y) :
    ∃ F D, M.mem D C ∧ Rc_cert_d φ (ja_env_l T) a F D := by
  obtain ⟨G,gc,sub,fn,entry⟩ := gh_club_prefix_graph Z φ tc rc bc tb rb ab ut single old
  obtain ⟨E,ec,te,_,ge⟩ := rd_bounded_enclosed_l K rc bc tb gc sub
  refine ⟨G,rc_local_cover_l K rc bc tb oa.transitive fn ⟨B,bc,tb,ab⟩ ⟨E,ec,te,ge⟩ φ (ja_env_l T) ?_⟩
  intro i ia y iy
  obtain ⟨z,hz⟩ := old i ia
  have eq := rc_value_unique_l P₀ φ (ja_env_l T) single ((entry i y).mp iy).2
    ((rc_value_sat_l Z.1 ..).mp hz.sound_l)
  subst z
  obtain ⟨W,wb,tw,yw,h⟩ := hz
  obtain ⟨D,H,cert,idh,ih⟩ := (rc_matrix_sat_l Z.1 φ (ja_env_l T) i y W).mp h
  obtain ⟨R,rw,rr,hs⟩ := cert.step i idh
  obtain ⟨v,vw,step⟩ := hs y yw ih
  have restr := res0_restriction_l K cert.function rr
  refine ⟨R,tb W wb R rw,v,tb W wb v vw,⟨restr.1,?_⟩,step⟩
  intro j x
  apply (restr.2 j x).trans
  apply and_congr_right
  intro ji
  constructor
  · intro jh
    exact (entry j x).mpr ⟨oa.transitive i ia j ji,cert.value_l jh⟩
  · intro jg
    obtain ⟨u,_,ju⟩ := cert.function.2.1 j (cert.hereditary i idh j ji)
    have eq := rc_value_unique_l P₀ φ (ja_env_l T) single (cert.value_l ju) ((entry j x).mp jg).2
    exact eq ▸ ju

#print axioms gh_club_prefix_cert
end UltimateL.Intro.RankMarker
