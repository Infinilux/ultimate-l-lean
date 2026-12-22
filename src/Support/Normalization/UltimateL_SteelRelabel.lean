import UltimateL_SteelExtRep
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! The finite-string numbering is interchangeable. The permutation and
all reindexed measure and ordinal-function tables are internal sets. -/
namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary

open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Maximality

universe u v
variable {M : Structure.{u}}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
/-- Every finite string in the target pulls back to the source, including
when the models have nonstandard natural numbers. -/
theorem Labels.image {N : Structure.{v}} (ZN : N.Models ZF) (j : FullMap M N)
    {w Q : M.Domain} (hw : M.IsOmega w) (labels : Labels (M := M) w Q) :
    Labels (M := N) (j.map w) (j.map Q) := by
  obtain ⟨S,f⟩ := labels.1
  have fn := fe_fn_image_l Z.1 ZN.1 j.map j.inj j.full
  have om := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZN) hw
  refine ⟨⟨_,(fn _ _ _).mp f⟩,fun s => ⟨?_,?_⟩,?_⟩
  · rintro ⟨k,hk,fs⟩
    obtain ⟨l,t,hl,ft,_,rfl⟩ := image_finite_function_pull_l Z ZN j.map j.inj j.full
      hw om hk (fn0_function_l (ZF.modelsKP ZN) fs)
    obtain ⟨n,hn,nt⟩ := (labels.2.1 t).mp ⟨l,hl,fn0_of_function_l (ZF.modelsKP Z) ft⟩
    exact ⟨_,j.mem.mpr hn,mapped_edge j nt⟩
  · rintro ⟨n,hn,ns⟩
    obtain ⟨m,hm,rfl⟩ := (j.full _ _).mp hn
    obtain ⟨t,mt,rfl⟩ := read_edge j f ns
    obtain ⟨k,hk,ft⟩ := (labels.2.1 t).mpr ⟨m,hm,mt⟩
    exact ⟨_,j.mem.mpr hk,(fn _ _ _).mp ft⟩
  · intro n m s ns ms
    obtain ⟨a,t,at',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full ns
    obtain ⟨b,u,bu,rfl,eq⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full ms
    obtain rfl := j.inj eq
    exact congrArg j.map (labels.2.2 _ _ _ at' bu)

#print axioms Labels.image

set_predicate SameLabel / sameLabel_m (Q Q' n n') in M :=
  ⟪∃ s, rd_entry0_sat_l(n,s,Q) ∧ rd_entry0_sat_l(n',s,Q')⟫

include Z in
theorem exists_label_permutation {w Q Q' : M.Domain}
    (labels : Labels (M := M) w Q) (labels' : Labels (M := M) w Q') :
    ∃ e, M.IsSetBijectionFromTo I e w w ∧
      ∀ n n', M.mem n w → (Rd_entry_d (M := M) n n' e ↔ SameLabel (M := M) Q Q' n n') := by
  obtain ⟨U,f⟩ := labels.1
  obtain ⟨U',f'⟩ := labels'.1
  have matchOne {a b P Q} (fP : Fn0_d (M := M) w a P)
      (fQ : Fn0_d (M := M) w b Q) (lP : Labels (M := M) w P) (lQ : Labels (M := M) w Q)
      (n : M.Domain) (hn : M.mem n w) :
      ∃ n', M.mem n' w ∧ SameLabel (M := M) P Q n n' ∧
        ∀ m, SameLabel (M := M) P Q n m → n' = m := by
    obtain ⟨s,_,ns⟩ := fP.2.1 n hn
    obtain ⟨n',hn',n's⟩ := (lQ.2.1 s).mp ((lP.2.1 s).mpr ⟨n,hn,ns⟩)
    refine ⟨n',hn',⟨s,ns,n's⟩,?_⟩
    rintro m ⟨t,nt,mt⟩
    obtain rfl := unique_edge fP nt ns
    exact lQ.2.2 _ _ _ n's mt
  obtainₛ (point) e, fn, graph := ⟪n ∈ w ↦ n' ∈ w | SameLabel(Q,Q',n,n')⟫ using I
  case value => exact matchOne f f' labels labels'
  refine ⟨e,⟨⟨fn,?_⟩,?_⟩,?_⟩
  · intro n m k nk mk
    obtain ⟨_,s,ns,ks⟩ := (graph n k).mp nk
    obtain ⟨_,t,mt,kt⟩ := (graph m k).mp mk
    obtain rfl := unique_edge f' kt ks
    exact labels.2.2 _ _ _ ns mt
  · intro k hk
    obtain ⟨n,hn,⟨s,ks,ns⟩,_⟩ := matchOne f' f labels' labels k hk
    exact ⟨n,hn,(graph n k).mpr ⟨hn,s,ns,ks⟩⟩
  · intro n n' hn
    exact (graph n n').trans (and_iff_right hn)

theorem SameLabel.step_iff {Q Q' x n m n' m' w U V : M.Domain}
    (f : Fn0_d (M := M) w U Q) (f' : Fn0_d (M := M) w V Q')
    (hn : SameLabel (M := M) Q Q' n n') (hm : SameLabel (M := M) Q Q' m m') :
    Step (M := M) Q x n m ↔ Step (M := M) Q' x n' m' := by
  obtain ⟨s,ns,n's⟩ := hn
  obtain ⟨t,mt,m't⟩ := hm
  constructor
  · rintro ⟨a,b,na,mb,rest⟩
    have eq₁ := unique_edge f na ns
    have eq₂ := unique_edge f mb mt
    exact ⟨a,b,eq₁.symm ▸ n's,eq₂.symm ▸ m't,rest⟩
  · rintro ⟨a,b,na,mb,rest⟩
    have eq₁ := unique_edge f' na n's
    have eq₂ := unique_edge f' mb m't
    exact ⟨a,b,eq₁.symm ▸ ns,eq₂.symm ▸ mt,rest⟩

include Z in
theorem exists_relabelled_table {w U e G : M.Domain}
    (map : M.IsSetBijectionFromTo I e w w)
    (fn : Fn0_d (M := M) w U G) :
    ∃ G', Fn0_d (M := M) w U G' ∧
      ∀ n j, Rd_entry_d (M := M) n j e →
        ∀ v, Rd_entry_d (M := M) n v G' ↔ Rd_entry_d (M := M) j v G := by
  let K := ZF.modelsKP Z
  obtain ⟨G',fg,law⟩ := ZF.exists_compositionFunction Z I map.1.1 (fn0_function_l K fn)
  refine ⟨G',fn0_of_function_l K fg,?_⟩
  intro n j nj v
  refine (law n v).trans ⟨?_,?_⟩
  · rintro ⟨_,k,nk,kv⟩
    exact (map.1.1.1.2 n k j nk nj) ▸ kv
  · intro jv
    exact ⟨map.1.1.input_mem_of_pairMember nj,j,nj,jv⟩

include Z in
theorem BadBranch.relabel {w X Q Q' p G G' x U U' e : M.Domain}
    (map : M.IsSetBijectionFromTo I e w w)
    (labels : Fn0_d (M := M) w U Q) (labels' : Fn0_d (M := M) w U' Q')
    (sameString : ∀ n j, Rd_entry_d (M := M) n j e → SameLabel (M := M) Q' Q n j)
    (agree : ∀ n j, Rd_entry_d (M := M) n j e →
      ∀ μ, Rd_entry_d (M := M) n μ G' ↔ Rd_entry_d (M := M) j μ G)
    (bad : BadBranch (M := M) w X Q p G x) :
    BadBranch (M := M) w X Q' p G' x := by
  obtain ⟨α,Y,F,ord,fn,values,drops⟩ := bad
  obtain ⟨F',fn',read⟩ := exists_relabelled_table Z map fn
  refine ⟨α,Y,F',ord,fn',?_,?_⟩
  · intro n hn f nf
    obtain ⟨j,hj,nj⟩ := map.1.1.2.2 n hn
    exact values j hj f ((read n j nj f).mp nf)
  · intro n hn m hm step f h μ nf mh mμ
    obtain ⟨j,hj,nj⟩ := map.1.1.2.2 n hn
    obtain ⟨k,hk,mk⟩ := map.1.1.2.2 m hm
    exact drops j hj k hk ((SameLabel.step_iff labels' labels (sameString n j nj) (sameString m k mk)).mp step)
      f h μ ((read n j nj f).mp nf) ((read m k mk h).mp mh) ((agree m k mk μ).mp mμ)

/-- The measure and branch clauses of Represents, with the support,
projection, and numbering kept fixed. -/
def RepresentsOn (w R A T X p Q : M.Domain) : Prop :=
  ∃ S G, Fn0_d (M := M) w S G ∧
    (∀ n μ, Rd_entry_d (M := M) n μ G →
      FilterZF.Maximal_d (ℳ := M) X μ ∧ CompleteOn (M := M) T μ) ∧
    (∀ x, M.mem x R → ∀ n m μ ρ, Rd_entry_d (M := M) n μ G →
      Rd_entry_d (M := M) m ρ G → Step (M := M) Q x n m → Projects (M := M) μ ρ p) ∧
    ∀ x, M.mem x R → (M.mem x A ↔ ¬ BadBranch (M := M) w X Q p G x)

include Z in
theorem RepresentsOn.relabel {w R A T X p Q Q' : M.Domain}
    (rep : RepresentsOn (M := M) w R A T X p Q)
    (labels : Labels (M := M) w Q) (labels' : Labels (M := M) w Q') :
    RepresentsOn (M := M) w R A T X p Q' := by
  obtain ⟨S,G,fn,good,projects,test⟩ := rep
  obtain ⟨U,labelFn⟩ := labels.1
  obtain ⟨U',labelFn'⟩ := labels'.1
  obtain ⟨e,map,matching⟩ := exists_label_permutation Z labels' labels
  obtain ⟨e',inv,invert⟩ := ZF.exists_inverseBijectionWithPairs Z I map
  obtain ⟨G',fn',read⟩ := exists_relabelled_table Z map fn
  have same n j (edge : Rd_entry_d (M := M) n j e) : SameLabel (M := M) Q' Q n j :=
    (matching n j (map.1.1.input_mem_of_pairMember edge)).mp edge
  refine ⟨S,G',fn',?_,?_,?_⟩
  · intro n μ edge
    obtain ⟨j,_,nj⟩ := map.1.1.2.2 n (fn'.bound_l edge).1
    exact good j μ ((read n j nj μ).mp edge)
  · intro x hx n m μ ρ nμ mρ step
    obtain ⟨j,_,nj⟩ := map.1.1.2.2 n (fn'.bound_l nμ).1
    obtain ⟨k,_,mk⟩ := map.1.1.2.2 m (fn'.bound_l mρ).1
    exact projects x hx j k μ ρ ((read n j nj μ).mp nμ) ((read m k mk ρ).mp mρ)
      ((SameLabel.step_iff labelFn' labelFn (same n j nj) (same m k mk)).mp step)
  · intro x hx
    have trans : BadBranch (M := M) w X Q p G x ↔ BadBranch (M := M) w X Q' p G' x := by
      refine ⟨BadBranch.relabel Z map labelFn labelFn' same read,?_⟩
      intro b
      apply BadBranch.relabel Z inv labelFn' labelFn ?_ ?_ b
      · intro j n jn
        obtain ⟨s,ns,js⟩ := same n j ((invert j n).mp jn)
        exact ⟨s,js,ns⟩
      · intro j n jn μ
        exact (read n j ((invert j n).mp jn) μ).symm
    exact (test x hx).trans (not_congr trans)

include Z in
/-- Changing the finite-string numbering preserves the full measure
representation, including the test by ordinal descent. -/
theorem Represents.relabel {w R A T : M.Domain}
    (rep : Represents (M := M) w R A T) {Q' : M.Domain}
    (labels' : Labels (M := M) w Q') :
    ∃ X p S G, Fn0_d (M := M) X X p ∧ Fn0_d (M := M) w S G ∧
      (∀ n μ, Rd_entry_d (M := M) n μ G →
        FilterZF.Maximal_d (ℳ := M) X μ ∧ CompleteOn (M := M) T μ) ∧
      (∀ x, M.mem x R → ∀ n m μ ρ, Rd_entry_d (M := M) n μ G →
        Rd_entry_d (M := M) m ρ G → Step (M := M) Q' x n m → Projects (M := M) μ ρ p) ∧
      ∀ x, M.mem x R → (M.mem x A ↔ ¬ BadBranch (M := M) w X Q' p G x) := by
  obtain ⟨X,Q,p,S,G,labels,fp,fn,good,projects,test⟩ := rep
  obtain ⟨S',G',h⟩ := RepresentsOn.relabel Z (X := X) (p := p) (A := A) (R := R)
    (T := T) ⟨S,G,fn,good,projects,test⟩ labels labels'
  exact ⟨X,p,S',G',fp,h⟩

section Tower
variable (CM : M.Models ZFC)
local_alias "ZG" => ZFC.models_zf_l CM
variable {w δ V P U R T : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d (pairs CM) δ V)
    (carrier : Ct_carrier_d (pairs CM) w V P)
    (a : CountablePresentation CM order g)
local_alias "N" => ft_structure_l ZG order g
local_alias "D" => extension_l M ZG P U P J
local_alias "e" => a.e.map
local_alias "i" => a.i.map
local_alias "j" => a.j

include hw rank carrier in
/-- For normalization only the support and its predecessor map need
ground codes. The numbering can be chosen freely in the extension. -/
theorem normalized_iff_old_support {A : D.Domain} :
    Normalized CM order g a w R T A ↔
      ∃ (X p : M.Domain) (Q : D.Domain), Fn0_d (M := M) X X p ∧
        Labels (M := D) (e w) Q ∧
        RepresentsOn (M := D) (e w) (i (j R)) A (e T) (e X) (e p) Q := by
  let ZN := ZFC.models_zf_l (ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l _ carrier) order g)
  let ZD := preserves_zf_l (ct_order_l ZG carrier order) ZG g
  have el : Elementary a.j := countable_elementary CM order g hw rank carrier a
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  have om : N.IsOmega (j w) :=
    (Formula.satisfies_isOmega_iff (image_env_l a.j ρ) .newest).mp
      ((el _ (by simp -implicitDefEqProofs) ρ).mp ((Formula.satisfies_isOmega_iff ρ .newest).mpr hw))
  have eq := (image_omega_kp_l i a.i.inj a.i.full ZN (ZF.modelsKP ZD) om).eq_l ZD.1
    (image_omega_kp_l e a.e.inj a.e.full ZG (ZF.modelsKP ZD) hw)
  have lift {Q} (h : Labels (M := N) (j w) Q) : Labels (M := D) (e w) (i Q) :=
    eq ▸ h.image ZN ZD a.i om
  constructor
  · rintro ⟨X,p,Q,S,G,fp,h,rest⟩
    exact ⟨X,p,i Q,fp,lift h,S,G,rest⟩
  · rintro ⟨X,p,Q,fp,h,rep⟩
    obtain ⟨Q',labels⟩ := labels_exists_in_tower CM order g hw rank carrier a
    obtain ⟨S,G,rest⟩ := rep.relabel ZD h (lift labels)
    exact ⟨X,p,Q',S,G,fp,labels,rest⟩

end Tower

#print axioms normalized_iff_old_support
#print axioms exists_label_permutation
#print axioms Represents.relabel
#print axioms SameLabel.step_iff
end UltimateL.Sealing.Measure
