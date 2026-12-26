import UBScaleOrdinalProjection
import UltimateL_WoodinGHSteelStationaryProjection

/-! Recoding a bounded set of used letters over an exact Woodin
alphabet. A literal old branch using those letters can be lifted over
any full image. A pruned branch always decodes to the original sign. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate SteelDecoderValue / steelDecoderValue_m (L f z₀ a z) in M using Z.1 :=
  ⟪(∃ q ∈ L, rd_entry0_sat_l(q,a,f) ∧ ∃ n, kpair0_sat_l(q,n,z)) ∨
    ((¬ ∃ q ∈ L, rd_entry0_sat_l(q,a,f)) ∧ Formula.satisfies_extensionalEq_iff_eq(z,z₀))⟫

include Z in
theorem steel_letter_recode {w δ Γ L Y : M.Domain}
    (pair : M.IsCartesianProduct I Y w Γ) (sub : M.MemberSubset L Y)
    (size : M.CardinalLessOrEqual I L δ) (nonempty : ∃ a, M.mem a Γ) :
    ∃ Q m, M.IsCartesianProduct I Q w δ ∧ M.IsSetFunctionFromTo I m Q Y ∧
      (∀ q y, Rd_entry_d q y m → ∀ i a, KPair_d M q i a → ∃ b, KPair_d M y i b) ∧
      (∀ y, M.mem y L → ∃ q, M.mem q Q ∧ Rd_entry_d q y m) := by
  obtain ⟨f,ff⟩ := size
  obtain ⟨z₀,zG⟩ := nonempty
  obtainₛ (point) d,df,gr := ⟪a ∈ δ ↦ z ∈ Γ | SteelDecoderValue(L,f,z₀,a,z)⟫ using I
  case value =>
    intro a aδ
    by_cases has : ∃ q, M.mem q L ∧ Rd_entry_d q a f
    · obtain ⟨q,ql,qa⟩ := has
      obtain ⟨i,_,z,zG,iz⟩ := (pair q).mp (sub _ ql)
      refine ⟨z,zG,.inl ⟨q,ql,qa,i,iz⟩,?_⟩
      intro z' alt
      rcases alt with ⟨r,rl,ra,j,jz⟩ | ⟨no,_⟩
      · obtain rfl := ff.2 q r a qa ra
        exact (kpair_injective_l M iz jz).2
      · exact (no ⟨q,ql,qa⟩).elim
    · refine ⟨z₀,zG,.inr ⟨has,rfl⟩,?_⟩
      intro z' alt
      rcases alt with ⟨q,ql,qa,_,_⟩ | ⟨_,eq⟩
      · exact (has ⟨q,ql,qa⟩).elim
      · exact eq.symm
  obtainₛ Q,qp := ⟪w × δ⟫ using I
  obtain ⟨m,cm⟩ := coordinate_map_exists Z qp pair df
  refine ⟨Q,m,qp,cm.1,fun _ _ row _ _ pq => coordinate_keep Z cm row pq,?_⟩
  intro y yl
  obtain ⟨i,iw,z,zG,yz⟩ := (pair y).mp (sub _ yl)
  obtain ⟨a,aδ,ya⟩ := ff.1.2.2 y yl
  obtain ⟨q,qa⟩ := I.total i a
  have hq := (qp q).mpr ⟨i,iw,a,aδ,qa⟩
  have da := (gr _ _).mpr ⟨aδ,.inl ⟨y,yl,ya,i,yz⟩⟩
  exact ⟨q,hq,(cm.2 q y).mpr ⟨hq,sub _ yl,i,a,z,qa,yz,da⟩⟩

section Image
variable {N : Structure.{v}} (CN : N.Models ZFC) (e : FullMap M N)
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include Z CN e in
theorem steel_recode_project_image {w δ L Y Q m H F T S : M.Domain}
    (hw : M.IsOmega w) (qp : M.IsCartesianProduct I Q w δ)
    (fs : Fseq_space_d I w Q F) (hs : Fseq_space_d I w Y H)
    (fm : M.IsSetFunctionFromTo I m Q Y)
    (keep : ∀ q y, Rd_entry_d q y m → ∀ i a, KPair_d M q i a → ∃ b, KPair_d M y i b)
    (hit : ∀ y, M.mem y L → ∃ q, M.mem q Q ∧ Rd_entry_d q y m)
    (pull : Tr_pull_d I m F T S) (x : N.Domain) :
    (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map S) x →
      Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map H) (e.map T) x) ∧
    ((∃ β, N.IsSetFunctionFromTo J β (e.map w) (e.map L) ∧ Branch_d (e.map H) (e.map T) β ∧
      N.IsLeftFunctionProjection J x β (e.map w) (e.map w)) →
      Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map S) x) := by
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw
  have f' := image_fseq_l Z ZN e.map e.inj e.full hw hw' fs
  have h' := image_fseq_l Z ZN e.map e.inj e.full hw hw' hs
  have qp' : N.IsCartesianProduct J (e.map Q) (e.map w) (e.map δ) :=
    image_product_l e.map e.inj e.full qp
  have fm' := image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN)) e.map e.inj e.full fm
  have pull' := image_tree_pullback_l Z ZN e.map e.inj e.full fm fs pull
  have keep' u v (uv : Rd_entry_d u v (e.map m)) i a (ui : KPair_d N u i a) :
      ∃ b, KPair_d N v i b := by
    obtain ⟨u₀,v₀,h,rfl,rfl⟩ := (image_entries_l e.map e.full fm.1.1 u v).mp uv
    obtain ⟨i₀,a₀,ui₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 e.map e.inj e.full ui
    obtain ⟨b,vb⟩ := keep _ _ h _ _ ui₀
    exact ⟨_,image_kpair_l e.map e.full vb⟩
  refine ⟨?_,?_⟩
  · rintro ⟨p,pf,pb,px⟩
    obtain ⟨q,qf,pq⟩ := ZF.fseq_compose_l J ZN fm' pf
    exact ⟨q,qf,(pull'.branch_l J ZN hw' fm' f' h' pf pq).mp pb,
      (recode_keeps_projection ZN qp' fm' pf pq keep').mp px⟩
  · rintro ⟨β,bf,bb,bx⟩
    have hit' y (yl : N.mem y (e.map L)) : ∃ q, N.mem q (e.map Q) ∧ Rd_entry_d q y (e.map m) := by
      obtain ⟨u,ul,rfl⟩ := (e.full _ _).mp yl
      obtain ⟨q,qq,qu⟩ := hit _ ul
      exact ⟨e.map q,e.mem.mpr qq,(image_entries_l e.map e.full fm.1.1 _ _).mpr ⟨q,u,qu,rfl,rfl⟩⟩
    let φ : BinarySchema 2 := ⟨closedₛ .existsE (.conj
      (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))⟩
    let ρ : Env N 2 := ⟨fun i => [β,e.map m].get i,fun _ => β⟩
    have law i u : φ.denote ρ i u ↔
        ∃ y, Rd_entry_d i y β ∧ Rd_entry_d u y (e.map m) := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZN.1]
      rfl
    obtain ⟨p,pf,rows⟩ := ZFC.uniformize_formula_l J CN φ ρ (X:=e.map w) (Y:=e.map Q)
      (fun i iw => by
        obtain ⟨y,yl,iy⟩ := bf.2.2 i iw
        obtain ⟨q,qq,qy⟩ := hit' _ yl
        exact ⟨q,qq,(law _ _).mpr ⟨y,iy,qy⟩⟩)
    have comp : Fseq_recode_d J (e.map m) p β := by
      refine ⟨bf.1.1,fun i y => ⟨?_,?_⟩⟩
      · intro iy
        obtain ⟨u,uq,iu⟩ := pf.2.2 i (bf.input_mem_of_pairMember iy)
        obtain ⟨z,iz,uz⟩ := (law _ _).mp (rows _ _ iu)
        exact ⟨u,iu,bf.1.2 i z y iz iy ▸ uz⟩
      · rintro ⟨u,iu,uy⟩
        obtain ⟨z,iz,uz⟩ := (law _ _).mp (rows _ _ iu)
        exact fm'.1.2 u z y uz uy ▸ iz
    exact ⟨p,pf,(pull'.branch_l J ZN hw' fm' f' h' pf comp).mpr bb,
      (recode_keeps_projection ZN qp' fm' pf comp keep').mpr bx⟩

end Image
#print axioms steel_recode_project_image
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
