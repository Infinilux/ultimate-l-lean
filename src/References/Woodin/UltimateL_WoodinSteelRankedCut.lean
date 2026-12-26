import UltimateL_WoodinSteelOrdinalCut
import UltimateL_SteelCofinalHelpers

/-! A complemented, downward-closed pointclass cuts the ordinal Wadge
ranks once unary Wadge semilinearity and an internal rank map are
available. Neither is obtained here by external well-foundedness. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Sealing Reduction
universe u
variable {D : Structure.{u}} (Z : D.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

omit Z in
private theorem reduces_complement_both {w R A A' B B' : D.Domain}
    (a : Cm_d R A A') (b : Cm_d R B B')
    (red : Reduces (M:=D) w R A B) : Reduces (M:=D) w R A' B' := by
  obtain ⟨h,m,read⟩ := red
  exact ⟨h,m,fun x hx y hy xy => ((a x).trans (and_iff_right hx)).trans
    ((not_congr (read x hx y hy xy)).trans ((b y).trans (and_iff_right hy)).symm)⟩

include Z in
/-- Complementing every argument gives another internal rank map of
the same strict Wadge order, so every dual has exactly the old rank. -/
theorem ranked_wadge_complement {w R P α f A B i j : D.Domain}
    (rank : RankedWadge w R P α f) (ab : Cm_d R A B)
    (ai : Rd_entry_d (M:=D) A i f) (bj : Rd_entry_d (M:=D) B j f) : i = j := by
  let hZF := Z
  have saved := rank
  obtain ⟨pow,ord,ff,fs,cmp⟩ := rank
  let hf := fn0_function_l K ff
  obtainₛ g,gf,read := ⟪X ∈ P ↦ k ∈ α | k ∈ α ∧ ∃ Y ∈ P,
    cm_sat_l(R,X,Y) ∧ rd_entry0_sat_l(Y,k,f)⟫ using I
  case total =>
    intro X xP
    obtain ⟨Y,cy⟩ := cm_exists_l K R X
    have yP := (pow Y).mpr (fun z hz => ((cy z).mp hz).1)
    obtain ⟨k,hk,yk⟩ := hf.2.2 Y yP
    exact ⟨k,hk,Y,yP,cy,yk⟩
  case unique =>
    rintro X _ k l ⟨_,Y,_,cy,yk⟩ ⟨_,V,_,cv,vl⟩
    exact hf.1.2 Y k l yk ((cm_unique_l Z.1 cv cy) ▸ vl)
  have rankG : RankedWadge w R P α g := by
    refine ⟨pow,ord,fn0_of_function_l K gf,?_,?_⟩
    · intro k hk
      obtain ⟨Y,yP,yk⟩ := fs k hk
      obtain ⟨X,cx⟩ := cm_exists_l K R Y
      have xP := (pow X).mpr (fun z hz => ((cx z).mp hz).1)
      exact ⟨X,xP,(read X k).mpr ⟨xP,hk,Y,yP,cm_symm_l ((pow Y).mp yP) cx,yk⟩⟩
    · intro X xP Y yP k hk l hl xk yl
      obtain ⟨_,_,C,cP,xc,ck⟩ := (read X k).mp xk
      obtain ⟨_,_,E,eP,ye,el⟩ := (read Y l).mp yl
      have xe : Reduces (M:=D) w R X Y ↔ Reduces (M:=D) w R C E :=
        ⟨reduces_complement_both xc ye,reduces_complement_both
          (cm_symm_l ((pow X).mp xP) xc) (cm_symm_l ((pow Y).mp yP) ye)⟩
      have ex : Reduces (M:=D) w R Y X ↔ Reduces (M:=D) w R E C :=
        ⟨reduces_complement_both ye xc,reduces_complement_both
          (cm_symm_l ((pow Y).mp yP) ye) (cm_symm_l ((pow X).mp xP) xc)⟩
      exact (and_congr xe (not_congr ex)).trans (cmp C cP E eP k hk l hl ck el)
  exact ranked_wadge_agrees Z saved rankG A i j ai ((read A j).mpr
    ⟨hf.input_mem_of_pairMember ai,hf.output_mem_of_pairMember bj,B,hf.input_mem_of_pairMember bj,ab,bj⟩)

/-- The unary form of Wadge semilinearity; the complement is literal,
so there is no classical complementability premise on the class. -/
def UnaryWadgeSemilinearity (w R : D.Domain) : Prop :=
  ∀ A B C : D.Domain, D.MemberSubset A R → D.MemberSubset B R → Cm_d R A C →
    Reduces (M:=D) w R B A ∨ Reduces (M:=D) w R C B

include Z in
theorem ordinal_cut_of_ranked_wadge_class {w R P α f Γ X : D.Domain}
    (rank : RankedWadge w R P α f) (semi : UnaryWadgeSemilinearity w R)
    (subsets : ∀ A, D.mem A Γ → D.MemberSubset A R)
    (compl : ∀ A A', D.mem A Γ → Cm_d R A A' → D.mem A' Γ)
    (down : ∀ A B, D.MemberSubset A R → D.mem B Γ → Reduces (M:=D) w R A B → D.mem A Γ)
    (xR : D.MemberSubset X R) (outside : ¬ D.mem X Γ) :
    ∃ η, D.IsOrdinal η ∧ WadgeOrdinalCut w R η Γ := by
  let hZF := Z
  have saved := rank
  obtain ⟨pow,ord,ff,fs,cmp⟩ := rank
  let hf := fn0_function_l K ff
  obtainₛ Bad,read := ⟪i ∈ α | ∃ A ∈ P, rd_entry0_sat_l(A,i,f) ∧ A ∉ Γ⟫
  have xP := (pow X).mpr xR
  obtain ⟨i,ia,xi⟩ := hf.2.2 X xP
  have bi := (read i).mpr ⟨ia,X,xP,xi,outside⟩
  obtain ⟨η,eb,min⟩ := KP.mem_minimal_exists_d K ⟨i,bi⟩
  obtain ⟨ηa,B,bP,bη,bOut⟩ := (read η).mp eb
  have bR := (pow B).mp bP
  refine ⟨η,ord.mem ηa,P,α,f,saved,fun A => ⟨?_,?_⟩⟩
  · intro aΓ
    have aR := subsets A aΓ
    have aP := (pow A).mpr aR
    obtain ⟨j,ja,aj⟩ := hf.2.2 A aP
    refine ⟨aP,j,?_,aj⟩
    rcases (ord.mem ja).trichotomy Z.1 (ord.mem ηa) (KP.difference_exists_d K)
      (KP.intersection_exists_d K j η) with eq | lt | gt
    · obtain rfl := Z.1.eq_of_same_members j η eq
      obtain ⟨C,ac⟩ := cm_exists_l K R A
      have cR : D.MemberSubset C R := fun z hz => ((ac z).mp hz).1
      have cP := (pow C).mpr cR
      have cΓ := compl A C aΓ ac
      rcases semi A B C aR bR ac with ba | cb
      · exact (bOut (down B A bR aΓ ba)).elim
      · obtain ⟨k,ka,ck⟩ := hf.2.2 C cP
        have eq := ranked_wadge_complement Z saved ac aj ck
        subst k
        have bc : Reduces (M:=D) w R B C := by
          apply Classical.byContradiction
          intro no
          exact KP.mem_irrefl_d K _ ((cmp C cP B bP _ (hf.output_mem_of_pairMember ck)
            _ (hf.output_mem_of_pairMember bη) ck bη).mp ⟨cb,no⟩)
        exact (bOut (down B C bR cΓ bc)).elim
    · exact lt
    · exact (bOut (down B A bR aΓ ((cmp B bP A aP η ηa j ja bη aj).mpr gt).1)).elim
  · rintro ⟨aP,j,je,aj⟩
    apply Classical.byContradiction
    intro notA
    exact min j ((read j).mpr ⟨hf.output_mem_of_pairMember aj,A,aP,aj,notA⟩) je

section SupportedClass
open InnerModel.Relative
variable {M : Structure.{u}} (ZM : M.Models ZF)
variable {w R Γ S : M.Domain} (s : Seed (M:=M) Γ R S)
local_alias "N" => relativeModel ZM S
local_alias "W" => la_model_zf_l S ZM s.transitive
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "r" => s.real ZM
local_alias "g" => gamma ZM s

/-- Internal downward and complement closure are inherited from the
ambient TopGamma. The cut needs only a faithful internal rank graph
and unary semilinearity; a separate Γ-initiality premise is unnecessary. -/
theorem relative_wadge_cut_of_outsider
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZM)) w R)
    (good : TopGamma (M:=M) w R Γ)
    {v X P α f : N.Domain} (small : Baire_d J v r)
    (rank : RankedWadge v r P α f) (semi : UnaryWadgeSemilinearity v r)
    (xR : N.MemberSubset X r) (outside : ¬ N.mem X g) :
    ∃ η : N.Domain, N.IsOrdinal η ∧ WadgeOrdinalCut v r η g := by
  have inner := la_inner_l ZM s.transitive
  let i : FullMap N M := ⟨Subtype.val,inner.inj,inner.full⟩
  have omega := KP.kp_omega_image_eq_l (ZF.modelsKP W) (ZF.modelsKP ZM)
    i.map i.inj i.full small.1 real.1
  apply ordinal_cut_of_ranked_wadge_class W rank semi ?_ ?_ ?_ xR outside
  · intro A aΓ
    exact (image_subset_iff_l i.map i.inj i.full).mp ((good A.val).mp (i.mem.mpr aΓ)).1
  · intro A B aΓ compl
    have sub : M.MemberSubset B.val R := (image_subset_iff_l i.map i.inj i.full).mpr
      (fun x hx => ((compl x).mp hx).1)
    have law : ComplIn (M:=M) R A.val B.val := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := (i.full r x).mp hx
      exact i.mem.trans (((compl y).trans (and_iff_right hy)).trans (not_congr i.mem.symm))
    exact i.mem.mp ((good B.val).mpr ⟨sub,ub_compl ZM real ((good A.val).mp (i.mem.mpr aΓ)).2 law⟩)
  · intro A B aR bΓ red
    have red' : Reduces (M:=M) w R A.val B.val := omega ▸ reduces_image_on_all_reals W ZM i small red
    exact i.mem.mp ((good A.val).mpr ⟨(image_subset_iff_l i.map i.inj i.full).mpr aR,
      ub_preimage ZM real ((good B.val).mp (i.mem.mpr bΓ)).2 red'⟩)

end SupportedClass

#print axioms ranked_wadge_complement
#print axioms ordinal_cut_of_ranked_wadge_class
#print axioms relative_wadge_cut_of_outsider
end UltimateL.Intro.WeakCollapse

