import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasurePoolQuotients
import YesMetaZFC.Tactic.DSL

/-! Internal uniqueness of quotient ranks under a genuinely set-coded
correspondence of representatives. The target chart may have only the
functions seen by a full inner model, not all functions of the ambient
forcing extension. We never identify ordinals by an *external* order
isomorphism of a potentially externally ill-founded model. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

-- Literal rank relation with a possibly restricted set of representatives.
structure RestrictedRankChart (D θ U G α q : M.Domain) : Prop where
  values : ∀ f, M.mem f G → Fn0_d D θ f
  ordinal : M.IsOrdinal α
  rank : M.IsSetFunctionFromTo I q G α
  onto : M.IsSetSurjectiveOnto I q G α
  read : ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
    (a = b ↔ Internal.Rp_eq_d θ U f g) ∧
    (M.mem a b ↔ ∃ A, M.mem A U ∧ ∀ i, M.mem i A → Rq_point_d θ f g i)

include Z in
theorem RestrictedRankChart.ofRq {D θ U G α q : M.Domain}
    (qdef : Rq_ordinal_quotient_d Z D θ U G α q) :
    RestrictedRankChart Z D θ U G α q :=
  ⟨fun f fG => fn0_of_function_l K ((qdef.space f).mp fG),
   qdef.ordinal,qdef.function,qdef.onto,qdef.read⟩

private set_predicate PairRanks / pairRanks_m (q r C a b) in M :=
  ⟪∃ f g, rd_entry0_sat_l(f,g,C) ∧ rd_entry0_sat_l(f,a,q) ∧ rd_entry0_sat_l(g,b,r)⟫

variable {G H α β q r C : M.Domain}

include Z in
theorem native_rank_correspondence
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (qf : M.IsSetFunctionFromTo I q G α) (qs : M.IsSetSurjectiveOnto I q G α)
    (rf : M.IsSetFunctionFromTo I r H β) (rs : M.IsSetSurjectiveOnto I r H β)
    (left : ∀ f, M.mem f G → ∃ g, M.mem g H ∧ Rd_entry_d f g C)
    (right : ∀ g, M.mem g H → ∃ f, M.mem f G ∧ Rd_entry_d f g C)
    (compat : ∀ a b a' b', PairRanks (M:=M) q r C a b → PairRanks (M:=M) q r C a' b' →
      (a=a' ↔ b=b') ∧ (M.mem a a' ↔ M.mem b b')) :
    α=β ∧ ∀ a b, PairRanks (M:=M) q r C a b → a=b := by
  obtainₛ (point) F,ff,graph := ⟪a ∈ α ↦ b ∈ β | PairRanks(q,r,C,a,b)⟫ using I
  case value =>
    intro a aa
    obtain ⟨f,fg,fa⟩ := qs a aa
    obtain ⟨g,gh,fgc⟩ := left f fg
    obtain ⟨b,bb,gb⟩ := rf.2.2 g gh
    refine ⟨b,bb,⟨f,g,fgc,fa,gb⟩,?_⟩
    exact fun b' h => (compat a b a b' ⟨f,g,fgc,fa,gb⟩ h).1.mp rfl
  have entry a b : Rd_entry_d a b F ↔ PairRanks (M:=M) q r C a b := by
    refine (graph a b).trans ⟨And.right,?_⟩
    rintro ⟨f,g,fg,fa,gb⟩
    exact ⟨qf.output_mem_of_pairMember fa,⟨f,g,fg,fa,gb⟩⟩
  have onto b (bb : M.mem b β) : ∃ a, M.mem a α ∧ Rd_entry_d a b F := by
    obtain ⟨g,gh,gb⟩ := rs b bb
    obtain ⟨f,fg,fgc⟩ := right g gh
    obtain ⟨a,aa,fa⟩ := qf.2.2 f fg
    exact ⟨a,aa,(entry a b).mpr ⟨f,g,fgc,fa,gb⟩⟩
  have ord {a b a' b'} (ab : Rd_entry_d a b F) (cd : Rd_entry_d a' b' F) :
      M.mem a a' ↔ M.mem b b' :=
    (compat a b a' b' ((entry a b).mp ab) ((entry a' b').mp cd)).2
  obtainₛ D,dr := ⟪a ∈ α | ∃ b, rd_entry0_sat_l(a,b,F) ∧ ¬ (a=b)⟫ using I
  have ident {a b} (ab : Rd_entry_d a b F) : a=b := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,xd,min⟩ := KP.mem_minimal_exists_d K
      (show ∃ a, M.mem a D from ⟨a,(dr a).mpr
        ⟨ff.input_mem_of_pairMember ab,b,ab,ne⟩⟩)
    obtain ⟨xa,y,xy,neq⟩ := (dr x).mp xd
    have below {c} (cx : M.mem c x) : Rd_entry_d c c F := by
      have ca := oa.transitive x xa c cx
      obtain ⟨d,db,cd⟩ := ff.2.2 c ca
      have eq : c=d := Classical.byContradiction
        (fun no => min c ((dr c).mpr ⟨ca,d,cd,no⟩) cx)
      exact eq ▸ cd
    apply neq
    apply Z.1.eq_of_same_members
    intro c
    constructor
    · intro cx
      exact (ord (below cx) xy).mp cx
    · intro cy
      obtain ⟨d,da,dc⟩ := onto c (ob.transitive y (ff.output_mem_of_pairMember xy) c cy)
      have dx := (ord dc xy).mpr cy
      have eq : c=d := ff.1.2 d c d dc (below dx)
      exact eq.symm ▸ dx
  refine ⟨Z.1.eq_of_same_members _ _ (fun a => ⟨?_,?_⟩),fun a b p => ident ((entry a b).mpr p)⟩
  · intro aa
    obtain ⟨b,bb,ab⟩ := ff.2.2 a aa
    exact (ident ab).symm ▸ bb
  · intro ab
    obtain ⟨c,ca,cb⟩ := onto a ab
    exact ident cb ▸ ca

include Z in
/-- If a real set C of representative pairs preserves the measured
equality and measured strict comparison on the two sides, the real
ordinal quotient labels agree pointwise; a merely external map is not
enough. Completeness and generic restriction are separate obligations. -/
theorem restricted_quotient_rank_identity
    {D E θ U V : M.Domain}
    (qdef : RestrictedRankChart Z D θ U G α q)
    (rdef : RestrictedRankChart Z E θ V H β r)
    (left : ∀ f, M.mem f G → ∃ g, M.mem g H ∧ Rd_entry_d f g C)
    (right : ∀ g, M.mem g H → ∃ f, M.mem f G ∧ Rd_entry_d f g C)
    (eqLaw : ∀ f f' g g', M.mem f G → M.mem f' G → M.mem g H → M.mem g' H →
      Rd_entry_d f g C → Rd_entry_d f' g' C →
        (Internal.Rp_eq_d θ U f f' ↔ Internal.Rp_eq_d θ V g g'))
    (ltLaw : ∀ f f' g g', M.mem f G → M.mem f' G → M.mem g H → M.mem g' H →
      Rd_entry_d f g C → Rd_entry_d f' g' C →
        ((∃ A, M.mem A U ∧ ∀ i, M.mem i A → Rq_point_d θ f f' i) ↔
         (∃ B, M.mem B V ∧ ∀ j, M.mem j B → Rq_point_d θ g g' j))) :
    α=β ∧ ∀ f g a b, Rd_entry_d f g C → Rd_entry_d f a q → Rd_entry_d g b r → a=b := by
  obtain ⟨eq,identity⟩ := native_rank_correspondence Z qdef.ordinal rdef.ordinal
    qdef.rank qdef.onto rdef.rank rdef.onto left right (C:=C) (by
      rintro a b a' b' ⟨f,g,fg,fa,gb⟩ ⟨f',g',fg',fa',gb'⟩
      have law1 := eqLaw f f' g g' (qdef.rank.input_mem_of_pairMember fa)
        (qdef.rank.input_mem_of_pairMember fa') (rdef.rank.input_mem_of_pairMember gb)
        (rdef.rank.input_mem_of_pairMember gb') fg fg'
      have law2 := ltLaw f f' g g' (qdef.rank.input_mem_of_pairMember fa)
        (qdef.rank.input_mem_of_pairMember fa') (rdef.rank.input_mem_of_pairMember gb)
        (rdef.rank.input_mem_of_pairMember gb') fg fg'
      have aLaw := qdef.read _ _ _ _ fa fa'
      have bLaw := rdef.read _ _ _ _ gb gb'
      exact ⟨aLaw.1.trans (law1.trans bLaw.1.symm),aLaw.2.trans (law2.trans bLaw.2.symm)⟩)
  exact ⟨eq,fun f g a b fg fa gb => identity a b ⟨f,g,fg,fa,gb⟩⟩

#print axioms RestrictedRankChart.ofRq
#print axioms native_rank_correspondence
#print axioms restricted_quotient_rank_identity
end UltimateL.HODSeat.UBScaleSource
