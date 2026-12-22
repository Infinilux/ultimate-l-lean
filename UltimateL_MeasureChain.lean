import UltimateL_MeasureGrowth

/-!
# The internal μ-chain for the countable tower

The stages after Y′ are not required to be countable. They are selected
from the full set of < μ sized elementary submodels, ordered here by
inclusion and agreement at a single fixed lower rank.
-/
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u
variable {M : Structure.{u}} {ω μ U X R A s i Y T H f V ρ Γ b t B Q F L P : M.Domain}
    (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ord(" R ")" => (fun x y => Rd_entry_d (M := M) x y R)
local notation "Stage" => XCond I Kind.full ω μ (fun x y => Rd_entry_d (M := M) x y R) A [μ,U,T]

set_predicate Jump / jump_m (μ V X Y) in M :=
  ⟪X ⊆ Y ∧ (∀ x ∈ V, x ∈ Y → x ∈ X) ∧
    ∃ s ∈ μ, s ∈ Y ∧ ∀ b ∈ X, b ∈ μ → b ∈ s⟫

set_predicate Next / next_m (μ V Q X Y) in M :=
  ⟪X ∈ Q → Y ∈ Q ∧ Jump(μ,V,X,Y)⟫

theorem drive (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (wμ : M.mem ω μ) (card : M.IsCardinal I μ)
    (high : V_d I Γ A) (lim : M.IsLimitOrdinal Γ) (wo : M.IsSetCodedWellOrder I R A)
    (base : Stage B) (pow : M.IsPowerSetOf P A)
    (step : ∀ X, Stage X → ∃ Y, Stage Y ∧ Jump (M := M) μ V X Y) :
    ∃ F, M.IsSetFunctionFromTo I F P P ∧
      ∀ X Y, M.PairMember I X Y F → Stage X → Stage Y ∧ Jump (M := M) μ V X Y := by
  obtain ⟨D,Q,L,pos⟩ := named_poset_exists C .full hw wμ card lim high wo
    (r := ord(R)) (names := [μ,U,T]) (fun _ _ _ _ => Iff.rfl)
    (fun _ h => h) (fun x h => base.1.1 x (base.2.1 x h))
  have read (X) : M.mem X Q ↔ Stage X := pos.exact_iff Z (std_of_numerals Z.1 std)
  let φ : BinarySchema 3 :=
    {code := closedₛ next_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let τ : Env M 3 := ⟨Fin.cases μ (Fin.cases V (fun _ => Q)),fun _ => Q⟩
  have sat X Y : φ.denote τ X Y ↔ Next (M := M) μ V Q X Y := readₛ next_sat_l ..
  obtain ⟨F,fn,sel⟩ := ZFC.uniformize_formula_l I C φ τ (X := P) (Y := P) (by
    intro X xp
    by_cases h : M.mem X Q
    · obtain ⟨Y,hy,jump⟩ := step X ((read X).mp h)
      exact ⟨Y,(pow Y).mpr hy.1.1,(sat _ _).mpr fun _ => ⟨(read _).mpr hy,jump⟩⟩
    · exact ⟨X,xp,(sat _ _).mpr fun q => (h q).elim⟩)
  refine ⟨F,fn,?_⟩
  intro X Y xy hx
  obtain ⟨yq,jump⟩ := (sat _ _).mp (sel _ _ xy) ((read _).mpr hx)
  exact ⟨(read _).mp yq,jump⟩

/-- The collapse rank V is held fixed along the whole chain. -/
structure Progress (M : Structure.{u}) (B V X : M.Domain) : Prop where
  extendsBase : M.MemberSubset B X
  agrees : ∀ x, M.mem x V → M.mem x X → M.mem x B

structure Chain (ω μ U T R A V B P L : M.Domain) : Prop where
  fn : M.IsSetFunctionFromTo I L μ P
  stages : ∀ i X, M.PairMember I i X L →
    XCond I .full ω μ (fun x y => Rd_entry_d (M := M) x y R) A [μ,U,T] X ∧ Progress M B V X
  increasing : ∀ i j X Y, M.mem i j → M.PairMember I i X L → M.PairMember I j Y L →
    M.MemberSubset X Y
  jumps : ∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X L → M.PairMember I j Y L →
    Jump (M := M) μ V X Y
  limit : ∀ j X, M.IsLimitOrdinal j → M.PairMember I j X L →
    ∀ x, M.mem x X ↔ ∃ i Y, M.mem i j ∧ M.PairMember I i Y L ∧ M.mem x Y

theorem chain (wf : WellFounded M.mem) (meas : Measure M μ U)
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (wμ : M.mem ω μ)
    (lt : M.mem ρ μ) (rank : V_d I ρ V)
    (high : V_d I Γ A) (lim : M.IsLimitOrdinal Γ)
    (rel : M.IsSetRelationOn I R A) (wo : M.IsSetCodedWellOrder I R A)
    (vt : M.MemberSubset V T) (base : Stage B) :
    ∃ P L, Chain C ω μ U T R A V B P L := by
  have card := (meas.measurable C hw wμ).1
  have reg := (meas.measurable C hw wμ).regular_l I Z
  obtain ⟨D,pow⟩ := ZF.exists_powerSet Z A
  obtain ⟨g,graph,ok⟩ := drive C hw std wμ card high lim wo base pow
    (V := V) (fun _ hx => meas.grow C hw std wμ lt rank high lim rel wo vt hx)
  obtain ⟨F,fn,first,step,un⟩ := mc_continuous_l I Z meas.ord pow ((pow B).mpr base.1.1) graph
  let valid (i : M.Domain) := M.mem i μ → ∀ X, M.PairMember I i X F →
      (Stage X ∧ Progress M B V X) ∧
      ∀ k Y, M.mem k i → M.PairMember I k Y F → M.MemberSubset Y X
  have all (i) : valid i := by
    refine wf.induction i (C := valid) ?_
    intro j ih jm X jx
    have jo := meas.ord.mem jm
    have earlier k (kj : M.mem k j) := ih k kj (meas.ord.transitive j jm k kj)
    rcases jo.classify Z.1 with empty | ⟨k,_,succ⟩ | limit
    · have eq := fn.1.2 j B X (first j empty jm) jx
      subst X
      exact ⟨⟨base,fun _ h => h,fun _ _ h => h⟩,fun k _ kj => (empty k kj).elim⟩
    · have kj := succ.predecessor_mem
      obtain ⟨Y,_,ky⟩ := fn.2.2 k (meas.ord.transitive _ jm _ kj)
      obtain ⟨⟨hy,py⟩,below⟩ := earlier k kj Y ky
      obtain ⟨hx,yx,low,_⟩ := ok Y X (step k j Y X succ ky jx) hy
      refine ⟨⟨hx,fun x xb => yx x (py.extendsBase _ xb),
        fun x xv xx => py.agrees _ xv (low x xv xx)⟩,?_⟩
      intro r H rj rh x xh
      apply yx x
      rcases (succ r).mp rj with rk|eq
      · exact below _ _ rk rh _ xh
      · have e := Z.1.eq_of_same_members r k eq
        exact (fn.1.2 k H Y (e ▸ rh) ky) ▸ xh
    obtainₛ f, cut := ⟪F ↾ j⟫ using I
    have ff := cut.isSetFunctionFromTo fn (meas.ord.transitive j jm)
    obtainₛ E,ran := ⟪ranₛ(f)⟫
    have source Y (hy : M.mem Y E) : ∃ k, M.mem k j ∧ M.PairMember I k Y F := by
      obtain ⟨k,ky⟩ := (ran Y).mp hy
      exact ⟨k,(cut.2 k Y).mp ky⟩
    have union : M.IsUnionOf X E := by
      intro x
      rw [un j X limit jx]
      exact ⟨fun ⟨k,Y,kj,ky,xy⟩ => ⟨Y,(ran Y).mpr ⟨k,(cut.2 k Y).mpr ⟨kj,ky⟩⟩,xy⟩,
        fun ⟨Y,ye,xy⟩ => (source _ ye).elim fun k h => ⟨k,Y,h.1,h.2,xy⟩⟩
    have stages Y (ye : M.mem Y E) : Stage Y ∧ Progress M B V Y := by
      obtain ⟨k,kj,ky⟩ := source Y ye
      exact (earlier k kj Y ky).1
    obtain ⟨k,kj⟩ := limit.2.1
    obtain ⟨Y₀,_,ky₀⟩ := ff.2.2 k kj
    have ye := (ran Y₀).mpr ⟨k,ky₀⟩
    have mono (Y H : M.Domain) (hy : M.mem Y E) (hh : M.mem H E) :
        M.MemberSubset Y H ∨ M.MemberSubset H Y := by
      obtain ⟨m,mj,my⟩ := source _ hy
      obtain ⟨l,lj,lh⟩ := source _ hh
      rcases KP.ordinal_trichotomy_l K (jo.mem mj) (jo.mem lj) with eq|ml|lm
      · have e := fn.1.2 l Y H (eq ▸ my) lh
        exact .inl (fun _ h => e ▸ h)
      · exact .inl ((earlier _ lj _ lh).2 _ _ ml my)
      · exact .inr ((earlier _ mj _ my).2 _ _ lm lh)
    have dir : DirectedOn M μ (fun _ _ => False) E := by
      have sub Y H (inc : M.MemberSubset Y H) : EndExt M μ (fun _ _ => False) H Y := by
        refine ⟨inc,?_⟩
        rintro x ⟨_,_,_,_,bad,_⟩
        exact bad.elim
      intro Y hy H hh
      rcases mono Y H hy hh with yh|hy'
      · exact ⟨H,hh,sub _ _ yh,EndExt.refl ..⟩
      · exact ⟨Y,hy,EndExt.refl ..,sub _ _ hy'⟩
    have fe : M.IsSetFunctionFromTo I f j E := ⟨ff.1,ff.2.1,fun k' kj' =>
      (ff.2.2 k' kj').imp fun Y h => ⟨(ran Y).mpr ⟨k',h.2⟩,h.2⟩⟩
    have ej := ZF.ordinal_image_bound_l I Z jo (ZF.exists_inclusionInjection Z I (fun _ h => h))
      fe (fun Y hy => ((ran Y).mp hy).imp fun _ h => ⟨ff.input_mem_of_pairMember h,h⟩)
    have size := small_union (k := .full) C hw wμ reg (strict_of_bound Z card jm ej)
      union (fun Y hy => (stages Y hy).1.2.2)
    have el := dir.elementary_union ⟨Y₀,ye⟩ union (fun Y hy => (stages Y hy).1.1)
    have bx : M.MemberSubset B X :=
      fun y yb => (union y).mpr ⟨Y₀,ye,(stages _ ye).2.extendsBase _ yb⟩
    refine ⟨⟨⟨el,fun y hy => bx _ (base.2.1 y hy),size⟩,bx,?_⟩,
      fun k Y kj ky y yy => (un j X limit jx y).mpr ⟨k,Y,kj,ky,yy⟩⟩
    intro y yv yx
    obtain ⟨Y,hY,yy⟩ := (union y).mp yx
    exact (stages _ hY).2.agrees y yv yy
  have inv i X (ix : M.PairMember I i X F) := all i (fn.input_mem_of_pairMember ix) X ix
  exact ⟨D,F,fn,fun i X ix => (inv i X ix).1,
    fun i j X Y ij ix jy => (inv _ _ jy).2 _ _ ij ix,
    fun i j X Y succ ix jy => (ok _ _ (step i j X Y succ ix jy) (inv i X ix).1.1).2,un⟩

end UltimateL.MeasureStep
