import UltimateL_Woodin44NativeClassQuotient
import YesMetaZFC.SetTheory.Filter.Countable
import YesMetaZFC.SetTheory.CountableChoice

/-! Native cone order for Chan--Jackson Theorem 3.2 Case I.
The actual class labels need only separate different classes on a
measure-one set; labels outside the local model use arbitrary defaults.
No choice of representatives of a quotient of ordinal-valued functions
or collection of such functions is required. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCjRankAt / ghCjRankAt_m (F d c a) in M using J :=
  ⟪∃ h, kpair0_sat_l(h,d,c) ∧ rd_entry0_sat_l(h,a,F)⟫

set_predicate GhCjBelowAt / ghCjBelowAt_m (F d c b) in M :=
  ⟪∃ i j, GhCjRankAt(F,d,c,i) ∧ GhCjRankAt(F,d,b,j) ∧ i ∈ j⟫

set_predicate GhCjCompare / ghCjCompare_m (U F c b) in M :=
  ⟪∃ A ∈ U, ∀ d ∈ A, GhCjBelowAt(F,d,c,b)⟫

set_predicate GhCjCompareSet / ghCjCompareSet_m (D F c b A) in M :=
  ⟪∀ d, d ∈ A ↔ d ∈ D ∧ GhCjBelowAt(F,d,c,b)⟫

/-- Exact uniform local rank read; ordinal bound need not be small. -/
structure GhCjOrdinalTable (D C F η : M.Domain) : Prop where
  ord : ∀ a, M.mem a η → M.IsOrdinal a
  unique : ∀ d c a b, GhCjRankAt F d c a → GhCjRankAt F d c b → a=b
  total : ∀ d, M.mem d D → ∀ c, M.mem c C → ∃ a, M.mem a η ∧ GhCjRankAt F d c a
  bound : ∀ d c a, GhCjRankAt F d c a → M.mem a η

theorem gh_cj_compare_set {D U F c b A : M.Domain} (fil : IsFilter_d (ℳ:=M) D U)
    (read : GhCjCompareSet D F c b A) :
    GhCjCompare U F c b ↔ M.mem A U := by
  constructor
  · rintro ⟨B,bu,law⟩
    exact fil.2.2.1 B A bu
      (fun d db => (read d).mpr ⟨fil.1 B bu d db,law d db⟩)
      (fun d da => ((read d).mp da).1)
  · exact fun au => ⟨A,au,fun d ha => ((read d).mp ha).2⟩

/-- A single countably complete cone order on actual equivalence classes.
This is Case I's majority comparison, with the local ordinal indices and
their separation on a large set explicitly stated. -/
theorem gh_cj_cone_class_order {w D C U F η : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (mu : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d (M:=M) w D U)
    (tab : GhCjOrdinalTable (M:=M) D C F η)
    (separate : ∀ c b, M.mem c C → M.mem b C → c ≠ b →
      ∃ A, M.mem A U ∧ ∀ d, M.mem d A → ∀ i j,
        GhCjRankAt F d c i → GhCjRankAt F d b j → i ≠ j) :
    ∃ O, M.IsSetCodedWellOrder J O C := by
  obtainₛ O, rel, read := ⟪c,b ∈ C | GhCjCompare(U,F,c,b)⟫ using J
  have irrefl c (co : GhCjCompare U F c c) : False := by
    obtain ⟨A,au,law⟩ := co
    obtain ⟨d,da⟩ := mu.2.1 A au
    obtain ⟨i,j,hi,hj,ij⟩ := law d da
    exact KP.mem_irrefl_d K i (tab.unique d c i j hi hj ▸ ij)
  have trans c b e (cb : GhCjCompare U F c b) (be : GhCjCompare U F b e) : GhCjCompare U F c e := by
    obtain ⟨A,au,law⟩ := cb
    obtain ⟨B,bu,row⟩ := be
    obtain ⟨H,hu,ha,hb⟩ := mu.1.2.2.2 A B au bu
    refine ⟨H,hu,fun d dh => ?_⟩
    obtain ⟨i,j,hi,hj,ij⟩ := law d (ha d dh)
    obtain ⟨j',l,hj',hl,jl⟩ := row d (hb d dh)
    obtain rfl := tab.unique d b j j' hj hj'
    exact ⟨i,l,hi,hl,(tab.ord l (tab.bound d e l hl)).transitive j jl i ij⟩
  have compare c b (hc : M.mem c C) (hb : M.mem b C) :
      c=b ∨ GhCjCompare U F c b ∨ GhCjCompare U F b c := by
    by_cases eq : c=b
    · exact .inl eq
    refine .inr ?_
    obtainₛ A,a := ⟪d ∈ D | GhCjBelowAt(F,d,c,b)⟫
    obtainₛ B,b' := ⟪d ∈ D | ¬ d ∈ A⟫
    obtainₛ P,p := ⟪𝒫(D)⟫
    rcases maximal_decides_d K p mu (fun d da => ((a d).mp da).1) b' with au|bu
    · exact .inl ⟨A,au,fun d da => ((a d).mp da).2⟩
    · obtain ⟨S,su,diff⟩ := separate c b hc hb eq
      obtain ⟨H,hu,hs,hB⟩ := mu.1.2.2.2 S B su bu
      refine .inr ⟨H,hu,fun d dh => ?_⟩
      have dd := mu.1.1 H hu d dh
      obtain ⟨i,io,hi⟩ := tab.total d dd c hc
      obtain ⟨j,jo,hj⟩ := tab.total d dd b hb
      rcases KP.ordinal_trichotomy_l K (tab.ord i io) (tab.ord j jo) with e|ij|ji
      · exact (diff d (hs d dh) i j hi hj e).elim
      · exact (((b' d).mp (hB d dh)).2 ((a d).mpr ⟨dd,i,j,hi,hj,ij⟩)).elim
      · exact ⟨j,i,hj,hi,ji⟩
  refine ⟨O,⟨rel.1,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · exact fun c _ cb => irrefl c ((read c c).mp cb).2.2
  · exact fun c hc b hb e he cb be =>
      (read c e).mpr ⟨hc,he,trans c b e ((read c b).mp cb).2.2 ((read b e).mp be).2.2⟩
  · intro c hc b hb
    rcases compare c b hc hb with eq|cb|bc
    · exact .inl (eq ▸ fun _ => Iff.rfl)
    · exact .inr (.inl ((read c b).mpr ⟨hc,hb,cb⟩))
    · exact .inr (.inr ((read b c).mpr ⟨hb,hc,bc⟩))
  · intro V sub ne
    apply Classical.byContradiction
    intro bad
    have smaller c (cv : M.mem c V) : ∃ b, M.mem b V ∧ Rd_entry_d b c O := by
      apply Classical.byContradiction
      intro h
      apply bad
      refine ⟨c,cv,fun b bv => ?_⟩
      rcases compare c b (sub c cv) (sub b bv) with eq|cb|bc
      · exact .inl (eq ▸ fun _ => Iff.rfl)
      · exact .inr ((read c b).mpr ⟨sub c cv,sub b bv,cb⟩)
      · exact (h ⟨b,bv,(read b c).mpr ⟨sub b bv,sub c cv,bc⟩⟩).elim
    obtainₛ B, _br, b := ⟪c, e ∈ V | rd_entry0_sat_l(e,c,O)⟫ using J
    obtain ⟨v,vv⟩ := ne
    obtain ⟨g,gfn,_,desc⟩ := dc V B v vv (fun c cv => by
      obtain ⟨e,ev,ec⟩ := smaller c cv
      exact ⟨e,ev,(b c e).mpr ⟨cv,ev,ec⟩⟩)
    obtainₛ (point) H,hfn,hread := ⟪n ∈ w ↦ A ∈ U | ∃ m ∈ w, ∃ x ∈ V, ∃ y ∈ V,
      Formula.satisfies_isSuccessor_iff(m,n) ∧ rd_entry0_sat_l(n,x,g) ∧ rd_entry0_sat_l(m,y,g) ∧
      GhCjCompareSet(D,F,y,x,A)⟫ using J
    case value =>
      intro n nw
      obtain ⟨m,mn,mw⟩ := hw.1.2 n nw
      obtain ⟨x,xv,nx⟩ := gfn.2.2 n nw
      obtain ⟨y,yv,my⟩ := gfn.2.2 m mw
      have yx := ((read y x).mp ((b x y).mp (desc n m x y mn nx my)).2.2).2.2
      obtainₛ A, a := ⟪d ∈ D | GhCjBelowAt(F,d,y,x)⟫
      refine ⟨A,(gh_cj_compare_set mu.1 a).mp yx,⟨m,mw,x,xv,y,yv,mn,nx,my,a⟩,?_⟩
      intro A' h
      obtain ⟨m',_,x',_,y',_,mn',nx',my',a'⟩ := h
      obtain rfl := mn.eq Z.1 mn'
      obtain rfl := gfn.1.2 n x x' nx nx'
      obtain rfl := gfn.1.2 m y y' my my'
      exact Z.1.eq_of_same_members A A' (fun d => (a d).trans (a' d).symm)
    obtain ⟨d,dd,all⟩ := cc H (fn0_of_function_l K hfn)
    obtainₛ S,s := ⟪a ∈ η | ∃ n ∈ w, ∃ x ∈ V,
      rd_entry0_sat_l(n,x,g) ∧ GhCjRankAt(F,d,x,a)⟫
    obtain ⟨o,_,ow⟩ := hw.1.1
    obtain ⟨x,xv,ox⟩ := gfn.2.2 o ow
    obtain ⟨a,ao,ha⟩ := tab.total d dd x (sub x xv)
    obtain ⟨l,ls,least⟩ := KP.mem_minimal_exists_d K ⟨a,(s a).mpr ⟨ao,o,ow,x,xv,ox,ha⟩⟩
    obtain ⟨_,n,nw,c,cv,nc,hc⟩ := (s l).mp ls
    obtain ⟨A,_,na⟩ := hfn.2.2 n nw
    obtain ⟨_,m,mw,c',_,b',bv,mn,nc',mb,hA⟩ := (hread n A).mp na
    obtain rfl := gfn.1.2 n c c' nc nc'
    obtain ⟨_,i,j,hi,hj,ij⟩ := (hA d).mp (all n A nw na)
    have eq := tab.unique d c j l hj hc
    exact least i ((s i).mpr ⟨tab.bound d b' i hi,m,mw,b',bv,mb,hi⟩) (eq ▸ ij)

#print axioms gh_cj_cone_class_order
end UltimateL.Intro.RankMarker
