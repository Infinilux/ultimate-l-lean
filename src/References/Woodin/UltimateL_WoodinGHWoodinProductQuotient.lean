import UltimateL_WoodinGHWoodinProductDense

/-! # The actual bounded ordinal quotient of Woodin's local Boolean labels

Not a product of externally chosen filter indices: the coordinate domain,
ordinal cutoff, quotient, row membership, product order, and generic meeting
point are all sets of the object ZF+DC model. Density of a represented set is
tested by its *actual quotient order*. This is (2.2) of Woodin 1.63 for
represented dense families. It does not by itself construct the class model
H∞, identify its full list of dense families, or prove the forcing factor. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U κ F δ Q : M.Domain}

set_predicate RowTruth / rowTruth_m (U T f) in M :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ p, rd_entry0_sat_l(i,p,f) ∧ rd_entry0_sat_l(i,p,T)⟫

set_predicate OrderTruth / orderTruth_m (U O f g) in M :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ p q, rd_entry0_sat_l(i,p,f) ∧ rd_entry0_sat_l(i,q,g) ∧
    Below(O,i,p,q)⟫

/-- Correctness for *every representative* of the quotient label. -/
def Realizes (Q U T X : M.Domain) : Prop :=
  ∀ f a, Rd_entry_d f a Q → (M.mem a X ↔ InRow U T f)

def Orders (Q U O V : M.Domain) : Prop :=
  ∀ f g a b, Rd_entry_d f a Q → Rd_entry_d g b Q →
    (Rd_entry_d a b V ↔ Refines U O f g)

private theorem read_unique (chart : Rq_ordinal_quotient_d Z I κ U F δ Q)
    (u : IsFilter_d (ℳ := M) I U) {T f g a : M.Domain}
    (fa : Rd_entry_d f a Q) (ga : Rd_entry_d g a Q)
    (p : InRow U T f) : InRow U T g := by
  obtain ⟨A,au,t⟩ := p
  obtain ⟨C,cu,eq⟩ := (chart.read f g a a fa ga).1.mp rfl
  obtain ⟨B,bu,ba,bc⟩ := u.2.2.2 A C au cu
  have ff := (chart.space f).mp (chart.function.input_mem_of_pairMember fa)
  refine ⟨B,bu,fun i hi => ?_⟩
  obtain ⟨k,ik,kt⟩ := t i (ba i hi)
  obtain ⟨l,_,il,jl⟩ := eq i (bc i hi)
  obtain rfl := ff.1.2 i k l ik il
  exact ⟨k,jl,kt⟩

private theorem order_unique (chart : Rq_ordinal_quotient_d Z I κ U F δ Q)
    (u : IsFilter_d (ℳ := M) I U) {O f f' g g' a b : M.Domain}
    (fa : Rd_entry_d f a Q) (f'a : Rd_entry_d f' a Q) (gb : Rd_entry_d g b Q) (g'b : Rd_entry_d g' b Q)
    (p : Refines U O f g) : Refines U O f' g' := by
  obtain ⟨A,au,t⟩ := p
  obtain ⟨S,su,eqf⟩ := (chart.read f f' a a fa f'a).1.mp rfl
  obtain ⟨D,du,eqg⟩ := (chart.read g g' b b gb g'b).1.mp rfl
  obtain ⟨E,eu,es,ed⟩ := u.2.2.2 S D su du
  obtain ⟨B,bu,ba,be⟩ := u.2.2.2 A E au eu
  have ff := (chart.space f).mp (chart.function.input_mem_of_pairMember fa)
  have gf := (chart.space g).mp (chart.function.input_mem_of_pairMember gb)
  refine ⟨B,bu,fun i hi => ?_⟩
  obtain ⟨k,l,ik,il,kl⟩ := t i (ba i hi)
  obtain ⟨k',_,ik',jk'⟩ := eqf i (es i (be i hi))
  obtain ⟨l',_,il',jl'⟩ := eqg i (ed i (be i hi))
  obtain rfl := ff.1.2 i k k' ik ik'
  obtain rfl := gf.1.2 i l l' il il'
  exact ⟨k,l,jk',jl',kl⟩

theorem realized_set (chart : Rq_ordinal_quotient_d Z I κ U F δ Q)
    (u : IsFilter_d (ℳ := M) I U) (T : M.Domain) :
    ∃ X, M.MemberSubset X δ ∧ Realizes Q U T X := by
  obtainₛ X,law := ⟪a ∈ δ | ∃ f ∈ F, rd_entry0_sat_l(f,a,Q) ∧ RowTruth(U,T,f)⟫
  refine ⟨X,fun _ h => ((law _).mp h).1,fun f a fa => ⟨?_,?_⟩⟩
  · intro ax
    obtain ⟨_,g,_,ga,hit⟩ := (law a).mp ax
    exact read_unique Z chart u ga fa hit
  · intro hit
    exact (law a).mpr ⟨chart.function.output_mem_of_pairMember fa,f,
      chart.function.input_mem_of_pairMember fa,fa,hit⟩

theorem realized_order (chart : Rq_ordinal_quotient_d Z I κ U F δ Q)
    (u : IsFilter_d (ℳ := M) I U) (O : M.Domain) :
    ∃ V, Orders Q U O V := by
  obtainₛ V,_rel,law := ⟪a,b ∈ δ | ∃ f ∈ F, ∃ g ∈ F,
    rd_entry0_sat_l(f,a,Q) ∧ rd_entry0_sat_l(g,b,Q) ∧ OrderTruth(U,O,f,g)⟫ using J
  refine ⟨V,fun f g a b fa gb => ⟨?_,?_⟩⟩
  · intro ab
    obtain ⟨_,_,f',_,g',_,f'a,g'b,hit⟩ := (law a b).mp ab
    exact order_unique Z chart u f'a fa g'b gb hit
  · intro hit
    exact (law a b).mpr ⟨chart.function.output_mem_of_pairMember fa,
      chart.function.output_mem_of_pairMember gb,f,chart.function.input_mem_of_pairMember fa,
      g,chart.function.input_mem_of_pairMember gb,fa,gb,hit⟩

/-- Four genuine objects: quotient map, condition labels, order, and
real-induced point set. Every represented dense family in the product is met
by this same point set. The countably complete measure is used to construct
the well-founded quotient; we are not given a chart. -/
theorem label_generic (I U κ B O H w : M.Domain)
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (u : Maximal_d (ℳ := M) I U) (cc : FilterZF.Cc_d w I U)
    (ord : M.IsOrdinal κ) (ne : ∃ p, M.mem p κ) :
    ∃ F δ Q B₀ V H₀, Rq_ordinal_quotient_d Z I κ U F δ Q ∧
      M.MemberSubset B₀ δ ∧ Realizes Q U B B₀ ∧ Orders Q U O V ∧
      M.MemberSubset H₀ δ ∧ Realizes Q U H H₀ ∧
      ∀ E, ∃ E₀, M.MemberSubset E₀ δ ∧ Realizes Q U E E₀ ∧
        ((Almost U fun i => LocallyDense κ B O E i →
          ∃ q, M.mem q κ ∧ Rd_entry_d i q B ∧ Rd_entry_d i q E ∧ Rd_entry_d i q H) →
        (∀ a, M.mem a B₀ → ∃ b, M.mem b B₀ ∧ M.mem b E₀ ∧ Rd_entry_d b a V) →
        ∃ b, M.mem b B₀ ∧ M.mem b E₀ ∧ M.mem b H₀) := by
  obtain ⟨F,δ,Q,chart⟩ := rq_ordinal_quotient_l Z hw dc ord ne u cc
  obtain ⟨B₀,bd,br⟩ := realized_set Z chart u.1 B
  obtain ⟨H₀,hd,hr⟩ := realized_set Z chart u.1 H
  obtain ⟨V,vr⟩ := realized_order Z chart u.1 O
  refine ⟨F,δ,Q,B₀,V,H₀,chart,bd,br,vr,hd,hr,fun E => ?_⟩
  obtain ⟨E₀,ed,er⟩ := realized_set Z chart u.1 E
  refine ⟨E₀,ed,er,?_⟩
  intro localHit dense
  have d : Dense I U κ B O E := by
    intro f ff fb
    obtain ⟨a,_,fa⟩ := chart.function.2.2 f ((chart.space f).mpr (fn0_function_l K ff))
    obtain ⟨b,bb,be,ba⟩ := dense a ((br f a fa).mpr fb)
    obtain ⟨g,gF,gb⟩ := chart.onto b (bd b bb)
    exact ⟨g,fn0_of_function_l K ((chart.space g).mp gF),(br g b gb).mp bb,
      (er g b gb).mp be,(vr g f b a gb fa).mp ba⟩
  obtain ⟨g,gf,gb,ge,gh⟩ := generic_hit Z u ord ne localHit d
  obtain ⟨b,_,ib⟩ := chart.function.2.2 g ((chart.space g).mpr (fn0_function_l K gf))
  exact ⟨b,(br g b ib).mpr gb,(er g b ib).mpr ge,(hr g b ib).mpr gh⟩

#print axioms realized_set
#print axioms realized_order
#print axioms label_generic
end UltimateL.Intro.RankMarker.WoodinProduct
