import UltimateL_WoodinGHPresentedLayerInSource

/-! A presented native carrier cannot protect a set whose predecessors
include a nonpresented set of reals. The original decode also has exact,
separate positive and exclusion requirements at the same ordinal code. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_native_carrier_real_section_presented {w R θ f g T A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (native : GhNativeCarrier Z w R θ f g T)
    (at' : M.mem A T) (ar : M.MemberSubset A R) :
    GhPresented Z w R θ A := by
  obtain ⟨E,P,F,pres,wf,read,edge,lit⟩ := native
  obtain ⟨a,al,aa⟩ := wf.onto A at'
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  obtain ⟨D,sec,red⟩ := gh_pair_section_reduces Z real idx al read
  obtain ⟨h,hmap,hit⟩ := gh_pair_map Z real idx fr
  have r : Reduces (M := M) w R A E := by
    apply reduces_trans Z real _ red
    refine ⟨h,hmap,?_⟩
    intro x xr y _ xy
    exact ((edge y a x A (lit x y xr (hit x y xy)) aa).symm).trans (sec y).symm
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l J Z real.1 w
  exact gh_presented_down Z real ad dc th space pres
    ((gh_signed_iff_either_reduces Z real space ar).mpr (.inl r))

theorem gh_nonpresented_real_set_blocks_native_ancestor {w R θ f g T X A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xt : M.mem X T) (ax : M.mem A X) (ar : M.MemberSubset A R)
    (miss : ¬ GhPresented Z w R θ A) : ¬ GhNativeCarrier Z w R θ f g T := by
  intro native
  have save := native
  obtain ⟨_,_,_,_,wf,_,_,_⟩ := native
  exact miss (gh_native_carrier_real_section_presented Z real ad dc th idx save (wf.transitive X xt A ax) ar)

/-- A fixed ordinal q, a true check at x, and exclusion of every other
candidate in the target carrier are exactly what the original formula
requires. A successful check at x alone cannot be substituted for this. -/
def GhOriginalDecodeCertificate (T x : M.Domain) : Prop :=
  ∃ hx : M.mem x T,
    let N := rt_model_l T ⟨⟨x,hx⟩⟩
    let r : N.Domain := ⟨x,hx⟩
    ∃ q : N.Domain,
      Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env N 1) (KP.ord0_m .newest) ∧
      Formula.satisfies (⟨Fin.cases r (fun _ => q),fun _ => q⟩ : Env N 2) decode ∧
      ∀ y : N.Domain, y ≠ r →
        ¬ Formula.satisfies (⟨Fin.cases y (fun _ => q),fun _ => q⟩ : Env N 2) decode

include Z in
theorem gh_original_root_certificate_iff {T x : M.Domain} (tr : M.TransitiveSet T) :
    GhNativeRootDecoder (M := M) T x decode ↔ GhOriginalDecodeCertificate (M := M) T x := by
  constructor
  · rintro ⟨hx,dec⟩
    let N := rt_model_l T ⟨⟨x,hx⟩⟩
    let r : N.Domain := ⟨x,hx⟩
    have ext := rt_model_ext_l Z.1 tr (show Nonempty {y // M.mem y T} from ⟨r⟩)
    obtain ⟨q,ord,law⟩ := (gh_raw_od_model_truth N r decode decode_closed).mp dec
    refine ⟨hx,q,ord,(law r).mpr (fun _ => Iff.rfl),?_⟩
    intro y neq yes
    exact neq (ext.eq_of_same_members y r ((law y).mp yes))
  · rintro ⟨hx,q,ord,yes,unique⟩
    let N := rt_model_l T ⟨⟨x,hx⟩⟩
    let r : N.Domain := ⟨x,hx⟩
    have ext := rt_model_ext_l Z.1 tr (show Nonempty {y // M.mem y T} from ⟨r⟩)
    refine ⟨hx,(gh_raw_od_model_truth N r decode decode_closed).mpr ⟨q,ord,?_⟩⟩
    intro y
    constructor
    · intro hy
      obtain rfl : y = r := Classical.byContradiction (fun n => unique y n hy)
      exact fun _ => Iff.rfl
    · intro hs
      obtain rfl := ext.eq_of_same_members y r hs
      exact yes

#print axioms gh_native_carrier_real_section_presented
#print axioms gh_nonpresented_real_set_blocks_native_ancestor
#print axioms gh_original_root_certificate_iff
end UltimateL.Intro.RankMarker
