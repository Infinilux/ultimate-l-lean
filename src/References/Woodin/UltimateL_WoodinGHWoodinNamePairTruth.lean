import UltimateL_WoodinGHWoodinNamePointSyntax
import UltimateL_WoodinGHVoteLowRetract
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

/-! In the joint point extension the two real coordinates are literally
the old exterior coordinates; the filter read from the first coordinate
is the actual G_x; and evaluation of an arbitrary name on its actual
support produces its value in the original ambient universe. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF LargeCardinal
open UltimateL.Sealing WoodinProduct.Hod
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4200000

theorem gh_name_pair_truth (e : FullMap N M) (ord : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {Y w S B L C f g D τ : N.Domain} (hw : N.IsOmega w) (supp : Supp_d N B D) (td : N.mem τ D)
    (idx : Kc_index_d J (e.map w) (e.map f) (e.map g)) {x y t G c : M.Domain}
    (fx : Fn0_d (e.map w) (e.map w) x) (fy : Fn0_d (e.map w) (e.map w) y)
    (pair : GhCodePair (e.map w) (e.map f) (e.map g) x y t)
    (dec : GhPrefixDecode (e.map S) (e.map C) (e.map Y) t)
    (point : GhWideFilter Z (e.map w) (e.map S) (e.map B) (e.map L) x G)
    (actual : Nv_value_d G (e.map D) (e.map τ) c) :
    GhWideNamePoint V Y w S B L C f g D τ ↔ GhWideCodeRead Z (e.map w) (e.map S) c y := by
  have so := (image_supp_l (ZF.modelsKP V) Z.1 e.map e.inj e.full).mp supp
  have named : Name_d M (e.map B) (e.map τ) := ⟨e.map D,e.mem.mpr td,so⟩
  obtain ⟨_,_,unique⟩ := gh_larson_native_value_functional Z (H:=G) named
  have compare {z a b F v : N.Domain} (zd : GhPrefixDecode S C Y z) (af : Fn0_d w w a)
      (bf : Fn0_d w w b) (p : GhCodePair w f g a b z)
      (filter : GhWideFilter V w S B L a F) (value : Nv_value_d F D τ v) :
      e.map b=y ∧ e.map v=c := by
    have zEq := gh_prefix_decode_unique Z (gh_prefix_decode_image Z V e zd) dec
    have joined := gh_code_pair_image V Z e p
    rw [zEq] at joined
    obtain ⟨aEq,bEq⟩ := gh_codePair_inj Z idx ((rq_fn_image_l V Z e.map e.inj e.full ..).mp af)
      ((rq_fn_image_l V Z e.map e.inj e.full ..).mp bf) fx fy joined pair
    have f' := gh_wide_filter_full_image Z V e ord hw filter
    rw [aEq] at f'
    have fEq := Z.1.eq_of_same_members (e.map F) G (fun q => (f' q).trans (point q).symm)
    have vv := gh_name_value_image Z V e value
    rw [fEq] at vv
    exact ⟨bEq,(unique (e.map v) ⟨e.map D,so,vv⟩).trans (unique c ⟨e.map D,so,actual⟩).symm⟩
  constructor
  · rintro ⟨z,a,b,F,v,zd,af,bf,p,ff,vv,read⟩
    obtain ⟨bEq,vEq⟩ := compare zd af bf p ff vv
    have hit := (gh_read_on_full_image Z V e ord hw).mp read
    simpa only [vEq,bEq] using hit
  · intro read
    obtain ⟨z,zd⟩ := gh_prefix_decode_exists V S C Y
    have zEq := gh_prefix_decode_unique Z (gh_prefix_decode_image Z V e zd) dec
    obtain ⟨f',g',ind⟩ := kc_index_exists_l V hw
    have same := pair_parameters_unique Z (ind.image_l V Z e.map e.inj e.full hw) idx
    obtain rfl : f'=f := e.inj same.1
    obtain rfl : g'=g := e.inj same.2
    have im : Fn0_d (e.map w) (e.map w) (e.map z) := zEq.symm ▸ pair.1
    obtain ⟨a,b,af,bf,p⟩ := gh_unpair_real V ind ((rq_fn_image_l V Z e.map e.inj e.full ..).mpr im)
    obtain ⟨F,ff⟩ := gh_woodin_local_point_filter V w S B L a
    obtain ⟨R,X,A,er,ev⟩ := nv_eval_exists_l V F D
    obtain ⟨v,_,edge⟩ := ev.function.2.1 τ td
    have vv : Nv_value_d F D τ v := ⟨td,R,X,A,er,ev,edge⟩
    obtain ⟨bEq,vEq⟩ := compare zd af bf p ff vv
    refine ⟨z,a,b,F,v,zd,af,bf,p,ff,vv,(gh_read_on_full_image Z V e ord hw).mpr ?_⟩
    simpa only [vEq,bEq] using read

#print axioms gh_name_pair_truth
end UltimateL.Intro.RankMarker
