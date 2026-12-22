import UltimateL_WoodinRemark44DownwardJensen
import YesMetaZFC.SetTheory.Collapse.RelationCongruence
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-!
Internal decoding for Goldberg–Hathaway, Lemma 9.3.
A real can have more than one name; the raw relation need not be
extensional on its labels. The decoded carrier, graph and Jensen
index are actual sets of the decoding model.
-/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Intro.Remark44.Bounded

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate CodeAnchorValue / codeAnchorValue_m (G F s) in M :=
  ⟪∀ a, ∀ y, rd_entry0_sat_l(s,a,G) → rd_entry0_sat_l(a,y,F) →
    Formula.satisfies_extensionalEq_iff_eq(y,s)⟫

include Z in
/-- The raw code names a transitive diagram verbatim. Duplicate names
for one anchored object are allowed. In the collapse, their values are
the original objects, not just isomorphic copies. -/
theorem collapsed_anchor {D P T G Y F : M.Domain}
    (h : Wc_map_d D P Y F)
    (chart : ∀ s a, Rd_entry_d s a G → M.mem a D)
    (pred : ∀ s a, Rd_entry_d s a G → ∀ b, M.mem b D →
      (Rd_entry_d b a P ↔ ∃ t, M.mem t s ∧ Rd_entry_d t b G))
    (full : ∀ s a t, Rd_entry_d s a G → M.mem t s → ∃ b, Rd_entry_d t b G)
    {s a y : M.Domain} (sa : Rd_entry_d s a G) (ay : Rd_entry_d a y F) :
    y = s := by
  let ρ : Env M 2 := ⟨Fin.cases G (fun _ => F), fun _ => T⟩
  let φ : UnarySchema 2 := ⟨closedₛ codeAnchorValue_m (.bound 1) (.bound 2) .newest⟩
  have read s : φ.denote ρ s ↔
      ∀ a y, Rd_entry_d s a G → Rd_entry_d a y F → y = s := by
    exact codeAnchorValue_sat_l Z.1 (ρ.push s) (.bound 1) (.bound 2) .newest
  have step s (ih : ∀ t, M.mem t s → φ.denote ρ t) : φ.denote ρ s := by
    apply (read s).mpr
    intro a y sa ay
    apply Z.1.eq_of_same_members y s
    intro t
    constructor
    · intro ty
      obtain ⟨b,bD,ba,bt⟩ := ((h.graph_l.2 a y ay).2.2 t).mp ty
      obtain ⟨q,qs,qb⟩ := (pred s a sa b bD).mp ba
      exact ((read q).mp (ih q qs) b t qb bt).symm ▸ qs
    · intro ts
      obtain ⟨b,tb⟩ := full s a t sa ts
      have bD := chart t b tb
      obtain ⟨v,_,bv⟩ := h.function.2.1 b bD
      have eq := (read t).mp (ih t ts) b v tb bv
      exact ((h.graph_l.2 a y ay).2.2 t).mpr
        ⟨b,bD,(pred s a sa b bD).mpr ⟨t,ts,tb⟩,eq ▸ bv⟩
  exact (read s).mp (ZF.mem_ind_l M Z I φ ρ step s) a y sa ay

/-- Transfer truth via the actual collapse's surjection. Equality in
the raw formula means equality of predecessor sets, not identity of
the real names. No external well-foundedness or choice of an internal
representative for each decoded element is required. -/
theorem collapse_formula {D P Y F : M.Domain}
    (hne : ∃ a, M.mem a D)
    (h : Wc_map_d D P Y F)
    (congr : ∀ a b, M.mem a D → M.mem b D →
      (∀ t, M.mem t D → (Rd_entry_d t a P ↔ Rd_entry_d t b P)) →
        ∀ p, M.mem p D → Rd_entry_d a p P → Rd_entry_d b p P)
    (ny : Nonempty {x : M.Domain // M.mem x Y}) :
    let L := smdl_structure_l I (R := P) hne
    let N := rt_model_l Y ny
    ∃ f : L.Domain → N.Domain,
      (∀ a, Rd_entry_d a.val (f a).val F) ∧ Function.Surjective f ∧
      ∀ {n} (φ : Formula 1 n) (ρ : Env L n),
        Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l f ρ) φ := by
  classical
  let L := smdl_structure_l I (R := P) hne
  let N := rt_model_l Y ny
  have vals (a : L.Domain) : ∃ x : N.Domain, Rd_entry_d a.val x.val F := by
    obtain ⟨x,xY,e⟩ := h.function.2.1 a.val a.property
    exact ⟨⟨x,xY⟩,e⟩
  let f (a : L.Domain) : N.Domain := Classical.choose (vals a)
  have e (a : L.Domain) : Rd_entry_d a.val (f a).val F := Classical.choose_spec (vals a)
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨a,aD,ax⟩ := h.onto x.val x.property
    exact ⟨⟨a,aD⟩,Subtype.ext ((fn0_function_l (ZF.modelsKP Z) h.function).1.2 a _ _
      (e ⟨a,aD⟩) ax)⟩
  have rel (a b : L.Domain) : L.mem a b ↔ N.mem (f a) (f b) :=
    h.member_l Z congr (e a) (e b)
  exact ⟨f,e,onto,fun φ ρ => formula_image_l f onto rel φ ρ⟩

/-- An ordinal definition over the raw real names. The inequality
between labels of the same value does not count as a second solution. -/
def RawDefinedAt {D P : M.Domain} (hne : ∃ a, M.mem a D)
    (x : (smdl_structure_l I (R := P) hne).Domain) : Prop :=
  let N := smdl_structure_l I (R := P) hne
  ∃ q : N.Domain,
    Formula.satisfies (⟨fun _ => q, fun _ => q⟩ : Env N 1) (KP.ord0_m .newest) ∧
    ∃ φ : Formula 1 2, φ.FreeClosed ∧
      ∀ y : N.Domain,
        Formula.satisfies (⟨Fin.cases y (fun _ => q), fun _ => q⟩ : Env N 2) φ ↔
          N.SameMembers y x

set_option maxHeartbeats 1200000 in
/-- A preserved real-name diagram gives the exact level over the
actual pinned seed, with the same pinned real ordinal-definable
there. The only size input is that its raw names are real. -/
theorem decode_jensen_below_theta {ω R D P G S x dS dx θ : M.Domain}
    (hne : ∃ a, M.mem a D) (dc : Dc_d I ω) (θR : Theta I R θ)
    (sub : M.MemberSubset D R) (trS : M.TransitiveSet S)
    (noChain : ∀ f, Fn0_d ω D f → ¬ Wf_desc_d P f)
    (congr : ∀ a b, M.mem a D → M.mem b D →
      (∀ t, M.mem t D → (Rd_entry_d t a P ↔ Rd_entry_d t b P)) →
        ∀ p, M.mem p D → Rd_entry_d a p P → Rd_entry_d b p P)
    (chart : ∀ s a, Rd_entry_d s a G → M.mem a D)
    (pred : ∀ s a, Rd_entry_d s a G → ∀ b, M.mem b D →
      (Rd_entry_d b a P ↔ ∃ t, M.mem t s ∧ Rd_entry_d t b G))
    (full : ∀ s a t, Rd_entry_d s a G → M.mem t s → ∃ b, Rd_entry_d t b G)
    (seedName : Rd_entry_d S dS G) (realName : Rd_entry_d x dx G)
    (ready : let L := smdl_structure_l I (R := P) hne
      let a : L.Domain := ⟨dS,chart S dS seedName⟩
      Formula.satisfies (⟨fun _ => a, fun _ => a⟩ : Env L 1) (jensenReady_m .newest))
    (defn : RawDefinedAt Z (P := P) hne ⟨dx,chart x dx realName⟩) :
    ∃ β Y F, Wc_map_d D P Y F ∧ PartialRealCode (M := M) R Y F ∧
      M.mem β θ ∧ Ja_d (M := M) S β Y ∧ DefinedOn (M := M) Y x := by
  let k := ZF.modelsKP Z
  obtain ⟨Y,F,h⟩ := wc_map_exists_l Z (wf_of_no_desc_l Z dc noChain)
  let L := smdl_structure_l I (R := P) hne
  let ds : L.Domain := ⟨dS,chart S dS seedName⟩
  let xr : L.Domain := ⟨dx,chart x dx realName⟩
  obtain ⟨s,sY,hs⟩ := h.function.2.1 dS ds.property
  have eqs := collapsed_anchor Z (T := S) h chart pred full seedName hs
  subst s
  let ny : Nonempty {y : M.Domain // M.mem y Y} := ⟨⟨S,sY⟩⟩
  let N := rt_model_l Y ny
  obtain ⟨f,edge,onto,truth⟩ := collapse_formula Z hne h congr ny
  have sfix : f ds = (⟨S,sY⟩ : N.Domain) :=
    Subtype.ext (collapsed_anchor Z (T := S) h chart pred full seedName (edge ds))
  have xfix : (f xr).val = x :=
    collapsed_anchor Z (T := S) h chart pred full realName (edge xr)
  have xY : M.mem x Y := xfix ▸ (f xr).property
  let ext := rt_model_ext_l Z.1 h.transitive ny
  let η : Env N 1 := ⟨fun _ => ⟨S,sY⟩,fun _ => ⟨S,sY⟩⟩
  have rh := (truth (jensenReady_m .newest) (⟨fun _ => ds,fun _ => ds⟩ : Env L 1)).mp ready
  have he : image_env_l f (⟨fun _ => ds,fun _ => ds⟩ : Env L 1) = η := by
    exact Env.mk.injEq .. |>.mpr ⟨funext (fun _ => sfix),funext (fun _ => sfix)⟩
  have good : JensenReady_d (M := N) (⟨S,sY⟩ : N.Domain) :=
    (jensenReady_sat_l ext η .newest).mp (he ▸ rh)
  obtain ⟨β,jY⟩ := jensen_ready_transitive_level Z h.transitive sY good
  have fcode := partialRealCode_of_surjection Z sub (fn0_function_l k h.function) h.onto
  refine ⟨β,Y,F,h,fcode,partial_level_below_theta Z θR trS jY fcode,jY,?_⟩
  obtain ⟨q,ord,φ,cl,law⟩ := defn
  have om : Formula.satisfies (⟨fun _ => f q,fun _ => f q⟩ : Env N 1) (KP.ord0_m .newest) :=
    (truth (KP.ord0_m .newest) (⟨fun _ => q,fun _ => q⟩ : Env L 1)).mp ord
  let inc : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective inc := fun _ _ p => Subtype.ext p
  have member (a : N.Domain) (z : M.Domain) :
      M.mem z (inc a) ↔ ∃ b : N.Domain, N.mem b a ∧ inc b = z :=
    ⟨fun hz => ⟨⟨z,h.transitive a.val a.property z hz⟩,hz,rfl⟩,
      fun ⟨_,hz,p⟩ => p ▸ hz⟩
  have oq : M.IsOrdinal (f q).val := by
    let v : Env N 1 := ⟨fun _ => f q,fun _ => f q⟩
    exact (KP.ord0_sat_l k (image_env_l inc v) .newest).mp
      ((delta0_image_l inc inj member (KP.ord0_delta_l .newest) v).mp om)
  refine ⟨xY,(f q).val,oq,(f q).property,φ,cl,?_⟩
  intro y hy z
  obtain ⟨a,fy⟩ := onto (⟨y,hy⟩ : N.Domain)
  let v : Env N 2 := ⟨Fin.cases ⟨y,hy⟩ (fun _ => f q),fun _ => f q⟩
  let ρ : Env L 2 := ⟨Fin.cases a (fun _ => q),fun _ => q⟩
  let υ : Env L 2 := ⟨Fin.cases a (fun _ => xr),fun _ => q⟩
  have im : image_env_l f ρ = v := by
    exact Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases fy (fun _ => rfl)),rfl⟩
  have equality : L.SameMembers a xr ↔ y = x := by
    have hEq := truth (Formula.extensionalEq (.bound 0) (.bound 1)) υ
    rw [Formula.satisfies_extensionalEq_iff,
      Formula.satisfies_extensionalEq_iff_eq ext] at hEq
    have heq : (f a).val = y := congrArg Subtype.val fy
    change L.SameMembers a xr ↔ f a = f xr at hEq
    refine hEq.trans ⟨fun hh => heq.symm.trans ((congrArg Subtype.val hh).trans xfix),?_⟩
    intro eq
    exact Subtype.ext (heq.trans (eq.trans xfix.symm))
  have ht := sc_relative_sat_l h.transitive ny φ cl v
    (((⟨fun i => [(f q).val,z].get i,fun _ => (f q).val⟩ : Env M 2).push y).push Y)
    .newest (fun i => .bound i.succ.castSucc) rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have tr := truth φ ρ
  rw [im] at tr
  exact ht.trans (tr.symm.trans ((law a).trans equality))

#print axioms collapsed_anchor
#print axioms collapse_formula
#print axioms decode_jensen_below_theta

end UltimateL.Intro.RankMarker
