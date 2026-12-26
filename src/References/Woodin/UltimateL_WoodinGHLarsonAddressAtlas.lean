import UltimateL_WoodinGHLarsonAtlasSound
import UltimateL_WoodinGHLarsonPointIncidence
import UltimateL_WoodinGHLarsonFilterSliceSound

/-! The bounded ordinal address quotient supplies the same-N diagonal
input for every actual operation schedule. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_actual_diagonal_input
    {w D U W V κ z H X q G L Ar Ops : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ord : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (family : ∀ f, M.mem f H ↔ Fn0_d D κ f ∧ GhVarAddressLarge (M:=M) U V f)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (ar : Fn0_d w w Ar) (ops : M.IsSetFunction J Ops)
    (one : ∀ k O, Rd_entry_d k O Ops → M.IsSetFunction J O)
    (total : ∀ k, M.mem k w → ∀ j, M.mem j w → Rd_entry_d k j Ar →
      ∀ t, Fn0_d j X t → ∃ O a, Rd_entry_d k O Ops ∧ Rd_entry_d t a O ∧ M.mem a X) :
    GhSameSDiagonalInput Z w D U κ z H X W V G L q Ar Ops := by
  refine ⟨hw,dc,ultra,cc,bounds.zeroBound,bounds.functions,ord,
    fun d Y dY => ⟨z,bounds.containsZero d Y dY⟩, bounds.bound,
    fun f hf => ((family f).mp hf).1,fun f hf => ((family f).mp hf).2,
    (fun f ff support => (family f).mpr ⟨ff,support⟩),
    qdata.function,qdata.onto,?_,atom,ar,ops,one,total⟩
  intro f g a b fa gb
  exact (qdata.read f g a b fa gb).1

include Z in
/-- Main semantic assembly. Once the local-chart sequence is supplied,
both directions of the exact original point-set reading and the
no-II property follow in the same model. -/
theorem gh_larson_strong_from_address_atlas
    {w X Hs O Runs P Q B τ E D U κ z H W V q G L Good Pcode Bcode Ocode Rcode Digit : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ords : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (family : ∀ f, M.mem f H ↔ Fn0_d D κ f ∧ GhVarAddressLarge (M:=M) U V f)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (turns : M.MemberSubset O w) (hist : Fseq_space_d J w X Hs)
    (runs : M.IsFunctionSpace J Runs w X) (parity : Gs_parity_d (M:=M) w O)
    (bf : M.IsSetFunction J B) (bu : M.mem Good U)
    (countable : ∀ d, M.mem d Good → ∀ Y, Rd_entry_d d Y V →
      ∃ e, Fn0_d w Y e ∧ M.IsSetSurjectiveOnto J e w Y)
    (atlas : GhLarsonForcingAtlas (M:=M) w X V G L Good P Q B τ E Pcode Bcode Ocode Rcode Digit)
    (pointTables : ∀ x, Fn0_d w w x → M.mem x E → ∃ T A, M.mem A U ∧
      ∀ d, M.mem d A → GhLarsonCoordinatePoint (M:=M) w V L T x d Pcode Bcode Ocode Rcode Digit) :
    ∃ S, (∀ y, M.mem y S ↔ M.mem y Runs ∧ GhLarsonSoundRun w P Q B τ E y) ∧
      (¬ ∃ σ, GhOrdinalWin (M:=M) false w X Hs O Runs S σ) ∧
      ∀ x, Fn0_d w w x → (M.mem x E ↔ ∃ F, GhLarsonFilterOn P Q B X F ∧ GhLarsonValueOn w τ F x) := by
  have diagonal Ar Ops (ar : Fn0_d w w Ar) (ops : M.IsSetFunction J Ops)
      (one : ∀ k O', Rd_entry_d k O' Ops → M.IsSetFunction J O')
      (total : ∀ k j, M.mem k w → M.mem j w → Rd_entry_d k j Ar →
        ∀ t, Fn0_d j X t → ∃ O' a, Rd_entry_d k O' Ops ∧ Rd_entry_d t a O' ∧ M.mem a X) :
      ∃ q', GhSameSDiagonalInput Z w D U κ z H X W V G L q' Ar Ops :=
    ⟨q,gh_larson_actual_diagonal_input Z hw dc ultra cc bounds ords family qdata atom ar ops one (fun k kw j jw => total k j kw jw)⟩
  obtain ⟨S,ss,noII⟩ :=
    gh_larson_atlas_payoff_and_no_second Z (D:=D) (κ:=κ) (z:=z) (H:=H) (YSpace:=W) hw turns hist runs parity bu countable diagonal atlas
  refine ⟨S,ss,noII,fun x xf => ⟨?_,?_⟩⟩
  · intro xe
    obtain ⟨T,A,au,point⟩ := pointTables x xf xe
    refine gh_larson_quotient_point_filter Z ultra.1.base_l ultra.2.1 bounds ords qdata
      (fun f hf => ((family f).mp hf).1) ?_ atom atlas.symbols atlas.globalView au xf point
    intro f ff all
    exact (family f).mpr ⟨ff,D,ultra.1.2.1,all⟩
  · rintro ⟨F,g,v⟩
    exact gh_larson_diagonal_global_sound Z (D:=D) (κ:=κ) (z:=z) (H:=H) (YSpace:=W) hw qdata.ordinal bf bu countable diagonal
      (fun d A Y f dg dA fn onto sub atom' =>
        gh_larson_atlas_sound_slice Z atlas dg dA fn onto sub atom') F x g xf v

#print axioms gh_larson_actual_diagonal_input
#print axioms gh_larson_strong_from_address_atlas
end UltimateL.Intro.RankMarker
