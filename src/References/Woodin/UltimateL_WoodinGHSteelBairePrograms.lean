import UltimateL_WoodinGHSteelQueryCatalogue
import UltimateL_WoodinDerivedHCAbsoluteness

/-! The recursive part of the Steel projective formula catalogue for
Baire-coded inputs. Atoms are interpreted in both models by an actual
named query; the fixed-code section is reflected through the full map. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w L P U : M.Domain} (ctx : SteelQueryContext C w L P U)
variable {G : M.Domain → Prop} (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l ctx.order Z gen
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (check : ∀ a, Gval_d M P U P G a (e.map a))

omit C in
private theorem steel_empty_tree_no_projection {N : Structure.{v}} (NQ : N.Models ZF)
    {w Q F T x : N.Domain} (hw : N.IsOmega w)
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP NQ)) w Q F) (empty : ∀ y, ¬ N.mem y T) :
    ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP NQ)) w w Q F T x := by
  rintro ⟨b,bf,br,_⟩
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨t,ht,_⟩ := (tree_branch_l (kp_pair_l (ZF.modelsKP NQ)) NQ hw fs bf).mp br z zw
  exact empty t ht

include ctx gen in
theorem steel_query_false :
    SteelQuery C ctx gen e (fun _ => False) (fun _ => False) := by
  obtain ⟨z,hz,zw⟩ := ctx.omega.1.1
  obtainₛ Q,pair := ⟪w × w⟫ using I
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z ctx.omega Q
  have tr : Tree_d F z := ⟨fun t ht => (hz t ht).elim,fun t ht _ _ _ => (hz t ht).elim⟩
  have sc : M.CardinalLessOrEqual I z w := ZF.exists_inclusionInjection Z I (fun t ht => (hz t ht).elim)
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) ctx.omega
  have fe := image_fseq_l Z ZE e.map e.inj e.full ctx.omega om fs
  have ez t : ¬ E.mem t (e.map z) := fun ht => by
    obtain ⟨u,uh,_⟩ := (e.full _ _).mp ht
    exact hz u uh
  have original x := steel_empty_tree_no_projection Z (T:=z) (x:=x) ctx.omega fs hz
  have lifted x := steel_empty_tree_no_projection ZE (T:=e.map z) (x:=x) om fe ez
  intro η ηL
  obtain ⟨κ,kL,ηκ⟩ := ctx.lim.2.2 η ηL
  refine ⟨κ,w,Q,F,z,z,ηκ,kL,⟨pair,fs,tr,sc,fun t ht => (hz t ht).elim,?_⟩,
    fun x _ => ⟨original x,False.elim⟩,fun x _ => ⟨lifted x,False.elim⟩⟩
  intro x _
  refine ⟨fun p => (original x p).elim,fun h => ?_⟩
  obtain ⟨N,Nf,_⟩ := h
  obtain ⟨t,ht,_⟩ := Nf.2.1 z zw
  exact (hz t ht).elim

/-- Both sides use the same fixed program. Existential real binding
takes the code of the old parameters followed by the witness. -/
inductive SteelBaireProgram (Atom : Type v) : Type v where
  | atom : Atom → SteelBaireProgram Atom
  | falsum : SteelBaireProgram Atom
  | neg : SteelBaireProgram Atom → SteelBaireProgram Atom
  | conj : SteelBaireProgram Atom → SteelBaireProgram Atom → SteelBaireProgram Atom
  | existsR : SteelBaireProgram Atom → SteelBaireProgram Atom

noncomputable def SteelBaireProgram.truth {Atom : Type v}
    (w Dig : M.Domain) (atom : Atom → M.Domain → Prop) :
    SteelBaireProgram Atom → M.Domain → Prop
  | .atom q, x => atom q x
  | .falsum, _ => False
  | .neg φ, x => ¬ φ.truth w Dig atom x
  | .conj φ ψ, x => φ.truth w Dig atom x ∧ ψ.truth w Dig atom x
  | .existsR φ, x => ∃ y r, Fn0_d w w y ∧ Rp_d I Dig x y r ∧ φ.truth w Dig atom r

include ctx gen check in
theorem steel_program_query {Atom : Type v}
    (lo : Atom → M.Domain → Prop) (hi : Atom → E.Domain → Prop)
    (atoms : ∀ a, SteelQuery C ctx gen e (lo a) (hi a))
    (program : SteelBaireProgram Atom) :
    SteelQuery C ctx gen e (program.truth C w ctx.Dig lo)
      (program.truth (preserves_zfc_l ctx.order C gen) (e.map w) (e.map ctx.Dig) hi) := by
  induction program with
  | atom p => exact atoms p
  | falsum => exact steel_query_false C ctx gen e
  | neg _ ih => exact steel_query_not C ctx gen e check ih
  | conj _ _ ih jh => exact steel_query_and C ctx gen e check ih jh
  | existsR _ ih => exact steel_query_exists C ctx gen e ih

include ctx gen in
theorem steel_query_on_old_real {h : M.Domain → Prop} {H : E.Domain → Prop}
    (query : SteelQuery C ctx gen e h H) {x : M.Domain} (fx : Fn0_d w w x) :
    h x ↔ H (e.map x) := by
  obtain ⟨_,X,Q,F,T,U',_,_,src,old,new⟩ := query w ctx.wL
  have fw := (fe_fn_image_l Z.1 ZE.1 e.map e.inj e.full _ _ _).mp fx
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) ctx.omega
  exact (old x fx).symm.trans
    ((Iff.intro (Tp_projection_d.image_l Z ZE e.map e.inj e.full src.pair)
      (tp_projection_reflect_l Z ZE e.map e.inj e.full ctx.omega om (ZFC.dc_l I C ctx.omega)
        src.pair src.words src.tree (fn0_function_l K fx))).trans (new _ fw))

#print axioms steel_program_query
#print axioms steel_query_on_old_real
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
