import UltimateL_WoodinGHWoodinProductRecovery
import UltimateL_WoodinGHWoodinActualPointProduct
import UltimateL_WoodinGHLarsonFirstExtensionFactor

/-! # Woodin Theorem 1.63, (2.2)–(2.3), in the same ambient model

The actual varying-HOD ground has, for every real, the genuine forcing
extension by its actual point filter. In the very same ambient model its
image is the least transitive full ZF class containing the ground and
the exterior real. This is the assertion H∞[G_x] = H∞[x], not merely
an identification of the two metatheoretic names for x and G_x. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF FilterZF
open UltimateL.Sealing
variable {M H₀ : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The least full ZF inner class containing an actual ground and one
actual exterior set, always relative to their specified ambient maps. -/
structure Adjoined {E : Structure.{0}} (e : FullMap H₀ M) (x : M.Domain) (j : FullMap E M) : Prop where
  zfc : E.Models ZFC
  ground : ∀ a : H₀.Domain, ∃ b, j.map b=e.map a
  contains : ∃ b, j.map b=x
  minimal : ∀ (P : Structure.{0}) (_ : P.Models ZF) (k : FullMap P M),
    (∀ a : H₀.Domain, ∃ b, k.map b=e.map a) → (∃ b, k.map b=x) →
    ∃ i : FullMap E P, ∀ y, k.map (i.map y)=j.map y

variable {I U F P w S x T : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "H" => model Z u.1 F
local_alias "e" => fullMap Z hw dc params u cc
local_alias "W" => ZFC.models_zf_l (model_zfc Z params u)
set_option maxHeartbeats 1500000

theorem bare_marked_point (space : Fseq_space_d J w w S) (B O z L C : Section I F)
    (rows : ∀ i : Index I, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i))
    (odes : ∀ i : Index I, Ob_d (param params i) i.val)
    (ba : Cba_d (kp_pair_l (ZF.modelsKP W)) (germ u.1 B) (germ u.1 O) (germ u.1 z))
    (fx : Fn0_d w w x) (fine : Large I U fun i => M.mem x i.val)
    (trueRow : ∀ (i : Index I) q, Rd_entry_d i.val q T ↔
      M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x)
    (gen : Generic_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T)) :
    ∃ G : M.Domain, M.MemberSubset G (e.map (germ u.1 B)) ∧ (∀ p : H.Domain, M.mem (e.map p) G ↔ point u.1 T p) ∧
      let G₀ := fun p => M.mem (e.map p) G
      let E := extension_l H W (germ u.1 B) (germ u.1 O) (germ u.1 z) G₀
      Generic_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) G₀ ∧
      ∃ (j : FullMap E M) (g : E.Domain), j.map g=G ∧ Adjoined e x j ∧
        (∀ a y, Gval_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) G₀ a y → j.map y=e.map a) ∧
        ∀ t y, Qval_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) G₀ t y → GhLarsonFibreValue e (germ u.1 B) t G (j.map y) := by
  obtain ⟨a,ar,_⟩ := rigid_omega Z hw dc params u cc
  have hS (p : M.Domain) : Hb_d p S := gh_wide_fseq_hod Z hw space p
  obtain ⟨b,br⟩ := constant_section (I:=I) (F:=F) Z S (fun _ p _ => hS p)
  have bh := (rigid_words Z hw dc params u cc space a b ar br).2
  have fns (i : Index I) : Fn0_d S (val B i) (val C i) := fn0_of_function_l K
    (gh_wide_fibre_sound Z hw space (hS (param params i)) (odes i) (B:=atRow Z params i B) (O:=atRow Z params i O)
      (z:=atRow Z params i z) (L:=atRow Z params i L) (C:=atRow Z params i C) (rows i)).2.1
  have ord := cond_order_l H W.1 (KP.exists_pair (ZF.modelsKP W)) ba.toBoolean_d
  obtain ⟨G,small,tag,j,g,jg,fix,read⟩ := native_generic_extension Z hw dc params u cc ord gen
  let used := fun p => M.mem (e.map p) G
  let E := extension_l H W (germ u.1 B) (germ u.1 O) (germ u.1 z) used
  have same : used=point u.1 T := funext fun p => propext (tag p)
  have generic : Generic_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) used := same.symm ▸ gen
  have data := native_recovery Z hw dc params u cc space B L C (fun i => (rows i).1)
    (fun i => (rows i).2.1) fns (fun i => (rows i).2.2.2.2.2) a b ar br fx fine trueRow small tag
  have both (Y : Structure.{0}) (V : Y.Models ZF) (k : FullMap Y M)
      (ground : ∀ p : H.Domain, ∃ v, k.map v=e.map p) : (∃ r, k.map r=x) ↔ ∃ g, k.map g=G := by
    have cover o (oo : M.IsOrdinal o) : ∃ v, k.map v=o := by
      obtain ⟨v,_,rfl⟩ := full_ordinals Z hw dc params u cc o oo
      exact ground v
    obtain ⟨wi,wiw⟩ := ZF.exists_omega V
    have ew := (image_omega_kp_l k.map k.inj k.full V K wiw).eq_l Z.1 hw
    obtain ⟨si,es⟩ := ground (germ u.1 b)
    obtain ⟨bi,eb⟩ := ground (germ u.1 B)
    obtain ⟨li,el⟩ := ground (germ u.1 L)
    obtain ⟨ci,ec⟩ := ground (germ u.1 C)
    have eqS := es.trans bh
    have h := @recover_iff M Z Y V k cover wi si bi li ci x G wiw
    rw [ew,eqS,eb,el,ec] at h
    exact h space fx data
  obtain ⟨p,hp⟩ := generic.inhabited
  obtain ⟨f,checks,ff,fi⟩ := check_map_l ord W generic hp
  have ground (p : H.Domain) : ∃ y, j.map y=e.map p := ⟨f p,fix p _ ((gval_check_map_l ord W generic hp f checks p (f p)).mpr rfl)⟩
  have we := preserves_zf_l ord W generic
  have hull : Adjoined e x j := by
    refine ⟨preserves_zfc_l ord (model_zfc Z params u) generic,ground,(both E we j ground).mpr ⟨g,jg⟩,?_⟩
    intro Y V k hbase hx
    obtain ⟨t,agree⟩ := gh_larson_full_factor e k hbase
    exact gh_larson_factor_realized_extension Z W V e k t agree j read ((both Y V k hbase).mp hx)
  exact ⟨G,small,tag,generic,j,g,jg,hull,fix,read⟩

theorem bare_point (space : Fseq_space_d J w w S) (B O z L C : Section I F)
    (rows : ∀ i : Index I, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i))
    (odes : ∀ i : Index I, Ob_d (param params i) i.val)
    (ba : Cba_d (kp_pair_l (ZF.modelsKP W)) (germ u.1 B) (germ u.1 O) (germ u.1 z))
    (fx : Fn0_d w w x) (fine : Large I U fun i => M.mem x i.val)
    (trueRow : ∀ (i : Index I) q, Rd_entry_d i.val q T ↔
      M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x)
    (gen : Generic_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T)) :
    ∃ G : M.Domain, M.MemberSubset G (e.map (germ u.1 B)) ∧ (∀ p : H.Domain, M.mem (e.map p) G ↔ point u.1 T p) ∧
      let G₀ := fun p => M.mem (e.map p) G
      let E := extension_l H W (germ u.1 B) (germ u.1 O) (germ u.1 z) G₀
      Generic_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) G₀ ∧
      ∃ (j : FullMap E M) (g : E.Domain), j.map g=G ∧ Adjoined e x j := by
  obtain ⟨G,small,tag,generic,j,g,jg,hull,_,_⟩ := bare_marked_point Z hw dc params u cc space B O z L C rows odes ba fx fine trueRow gen
  exact ⟨G,small,tag,generic,j,g,jg,hull⟩

#print axioms bare_marked_point
#print axioms bare_point
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
