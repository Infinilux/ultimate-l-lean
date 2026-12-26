import UBRelativeFirstHartogsGraph
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

/-- A countable ordinal has an actual HC presentation including the ordinal itself. -/
theorem vp_countable_ordinal_hc {w a:M.Domain} (hw:M.IsOmega w)
    (oa:M.IsOrdinal a) (small:M.CardinalLessOrEqual J a w) : HCActual (M:=M) w a := by
  obtain ⟨T,tr⟩ := KP.exists_insert K a a
  have trans:M.TransitiveSet T := by
    intro v vT b bv
    rcases (tr v).mp vT with va|eq
    · exact (tr b).mpr (.inl (oa.transitive v va b bv))
    · exact (tr b).mpr (.inl (eq ▸ bv))
  obtain ⟨h,hi⟩ := ZF.countable_insert_l J Z hw small tr
  exact ⟨T,h,trans,(tr a).mpr (.inr rfl),fn0_of_function_l K hi.1,fun a _ b _ i _ ai bi=>hi.2 a b i ai bi⟩

/-- Every ordinal below the local first Hartogs cutoff admits a real code
in the degree's *own* relative universe. Its exact decoded ordinal is
preserved by the actual inclusion of this universe into the ambient model. -/
theorem vp_first_graph_local_hc {w o f g R S D B F x d a v:M.Domain}
    (real:Baire_d J w R) (oe:∀ z,¬ M.mem z o) (idx:Kc_index_d J w f g)
    (xr:M.mem x R) (degree:RelDegree R S x d)
    (graph:VpFirstGraph Z S D B F) (da:Entry_d M d a F) (va:M.mem v a) :
    ∃ b,M.mem b R ∧ RelLe S b x ∧ HCDecoded (M:=M) w o f g b v := by
  obtain ⟨T,seed⟩ := seed_exists Z S d
  let N := relativeModel Z T
  let W := la_model_zf_l T Z seed.transitive
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨a',eq,_,w',hw',hart⟩ := graph.2 d a da T seed
  have va' : M.mem v (e.map a') := by change M.mem v a'.val; rw [eq]; exact va
  obtain ⟨v',vv',ev⟩ := (e.full a' v).mp va'
  change v'.val=v at ev
  have hc := vp_countable_ordinal_hc W hw' (hart.1.mem vv') ((hart.2 v' (hart.1.mem vv')).mp vv')
  obtain ⟨z,ze,zw⟩ := hw'.1.1
  obtain ⟨f',g',idx'⟩ := kc_index_exists_l W hw'
  obtain ⟨C,h,cover⟩ := hc
  obtain ⟨b,P,Q,bf,code⟩ := kc_object_encode_l W hw' zw idx' cover
  have ew := image_omega_kp_l e.map e.inj e.full W K hw'
  have we:w'.val=w := ew.eq_l Z.1 real.1
  have ee:z.val=o := by
    apply Z.1.eq_of_same_members
    intro b
    exact ⟨fun bz=>by obtain ⟨c,cz,_⟩:= (e.full z b).mp bz; exact (ze c cz).elim,
      fun bo=>(oe b bo).elim⟩
  have ix := Kc_index_d.image_l W Z e.map e.inj e.full hw' idx'
  change Kc_index_d J w'.val f'.val g'.val at ix
  obtain ⟨fe,ge⟩ := kc_index_unique Z (we ▸ ix) idx
  have carry := Kc_iso_d.image_l W Z e.map e.inj e.full code
  change Kc_iso_d w'.val z.val f'.val g'.val b.val P.val C.val Q.val v'.val at carry
  rw [we,ee,fe,ge,ev] at carry
  have bfn := (rq_fn_image_l W Z e.map e.inj e.full w' w' b).mp bf.1
  change Fn0_d w'.val w'.val b.val at bfn
  have br : M.mem b.val R := (real.2 b.val).mpr (fn0_function_l K (we ▸ bfn))
  obtain ⟨U,su⟩ := seed_exists Z S x
  have bl : RelLe S b.val x := (rel_le_seed Z su).mpr ((relative_degree_factor Z real xr su degree seed b.val).mpr b.property)
  exact ⟨b.val,br,bl,P.val,C.val,Q.val,carry⟩

#print axioms vp_countable_ordinal_hc
#print axioms vp_first_graph_local_hc
end UltimateL.HODSeat.RelativeDegree.Vopenka
