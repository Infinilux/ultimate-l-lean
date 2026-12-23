import UltimateL_WoodinGHHartogsCharts
import UltimateL_WoodinGHCodingLadders

/-! Full length, not just all lengths below κ: a single partial decoder
covers every κ by ω array of ordinals below κ. Even an external array has
a code in the full-real source. Its graph is recovered using bounded
relations in that source. This is the surjectivity part of good coding;
it asserts no pointclass bounds on the fibers or on response functions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M L : Structure.{0}} (Z : M.Models ZF) (W : L.Models ZF) (e : FullMap L M)
local_alias "K" => ZF.modelsKP Z
local_alias "k" => ZF.modelsKP W
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l k

set_predicate GhFullArrayCell / ghFullArrayCell_m (R A κ P H d v) in M :=
  ⟪∃ x ∈ R, ∃ p ∈ A, kpair0_sat_l(d,x,p) ∧ ∃ U ∈ P, rd_entry0_sat_l(x,U,H) ∧
    rd_entry0_sat_l(p,v,U) ∧ ∀ v' ∈ κ, rd_entry0_sat_l(p,v',U) → GhEqual(v',v)⟫

theorem ghFullArrayCell_delta {n} (R A κ P H d v : Term n) :
    (ghFullArrayCell_m R A κ P H d v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..))))))))

include Z in
private theorem nativeArrayDecoder {w R κ A U P H : L.Domain}
    (axis : L.IsCartesianProduct I A κ w) (cube : L.IsCartesianProduct I U A κ)
    (chart : L.IsSetFunctionFromTo I H R P)
    (all : ∀ S, M.MemberSubset S (e.map U) → ∃ b x : L.Domain, e.map b = S ∧
      L.mem x R ∧ Rd_entry_d x b H) :
    ∃ D : L.Domain, GhDecoder (M:=M) (e.map w) (e.map R) (e.map κ) (e.map κ) (e.map D) := by
  obtainₛ Q,dom := ⟪R × A⟫ using I
  have a := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full axis
  have u := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full cube
  have q := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full dom
  have h := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full chart
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ ghFullArrayCell_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ ghFullArrayCell_delta .. }
  let ρ : Env L 5 := ⟨fun i => [R,A,κ,P,H].get i, fun _ => w⟩
  obtain ⟨D,read⟩ := gh_image_relation Z k e φ ρ Q κ
  have data d v : Rd_entry_d d v (e.map D) ↔ M.mem d (e.map Q) ∧ M.mem v (e.map κ) ∧
      GhFullArrayCell (e.map R) (e.map A) (e.map κ) (e.map P) (e.map H) d v := by
    rw [read]
    simp only [schema_eval,φ,ghFullArrayCell_sat_l Z.1]
    rfl
  refine ⟨D,⟨?_,?_⟩⟩
  · rintro x _ i _ n _ v t ⟨p,d,pin,dxp,dv⟩ ⟨p',d',pin',dxp',dt⟩
    obtain rfl := J.unique pin pin'
    obtain rfl := J.unique dxp dxp'
    obtain ⟨_,_,x₀,_,p₀,_,zp,U₀,_,xU,pv,_⟩ := (data d v).mp dv
    obtain ⟨_,_,x₁,_,p₁,_,zp',U₁,_,xV,_,unique⟩ := (data d t).mp dt
    obtain ⟨rfl,rfl⟩ := J.injective zp zp'
    obtain rfl := h.1.2 x₀ U₀ U₁ xU xV
    exact unique v ((data d v).mp dv).2.1 pv
  · intro T B words table
    let A' := e.map A
    let κ' := e.map κ
    let w' := e.map w
    let U' := e.map U
    obtainₛ S,row := ⟪s ∈ U' | ∃ p ∈ A', ∃ v ∈ κ', kpair0_sat_l(s,p,v) ∧
      ∃ i ∈ κ', ∃ n ∈ w', kpair0_sat_l(p,i,n) ∧
        ∃ b ∈ T, rd_entry0_sat_l(i,b,B) ∧ rd_entry0_sat_l(n,v,b)⟫
    obtain ⟨u₀,x,ex,xr,xu⟩ := all S (fun _ h => ((row _).mp h).1)
    have xx := e.mem.mpr xr
    have entry := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp xu
    have named : Rd_entry_d (e.map x) S (e.map H) := ex ▸ entry
    refine ⟨e.map x,xx,?_⟩
    intro i b n v ib nv
    have ik := (table.bound_l ib).1
    have bt := (table.bound_l ib).2
    have bf := (words b).mp bt
    obtain ⟨nw,vk⟩ := bf.bound_l nv
    obtain ⟨p,pin⟩ := J.total i n
    have pa := (a p).mpr ⟨i,ik,n,nw,pin⟩
    obtain ⟨d,dx⟩ := J.total (e.map x) p
    have cell {s : M.Domain} (sv : J.Codes s p v) : M.mem s S :=
      (row s).mpr ⟨(u s).mpr ⟨p,pa,v,vk,sv⟩,p,pa,v,vk,sv,i,ik,n,nw,pin,b,bt,ib,nv⟩
    obtain ⟨s,sv⟩ := J.total p v
    refine ⟨p,d,pin,dx,(data d v).mpr ⟨(q d).mpr ⟨e.map x,xx,p,pa,dx⟩,vk,
      e.map x,xx,p,pa,dx,S,h.output_mem_of_pairMember named,named,⟨s,sv,cell sv⟩,?_⟩⟩
    rintro t tk ⟨s',st,ss⟩
    obtain ⟨_,p',_,t',_,pt,j,_,m,_,jm,b',bt',jb,mt⟩ := (row s').mp ss
    obtain ⟨rfl,rfl⟩ := J.injective st pt
    obtain ⟨rfl,rfl⟩ := J.injective pin jm
    obtain rfl := table.2.2 i ik b bt b' bt' ib jb
    exact bf.2.2 n nw t tk v vk mt nv

/-- A possibly external κ-length array, not a family of separate
short charts, is represented by one real in the smaller model. -/
theorem gh_full_length_native_decoder {w R κ F : L.Domain}
    (real : Baire_d J (e.map w) (e.map R)) (ad : AD_d J) (hw : L.IsOmega w)
    (inf : L.IsInfiniteCardinal I w κ) (ord : M.IsOrdinal (e.map κ))
    (fn : M.IsSetFunctionFromTo J (e.map F) (e.map R) (e.map κ))
    (onto : M.IsSetSurjectiveOnto J (e.map F) (e.map R) (e.map κ)) :
    ∃ D : L.Domain, GhDecoder (M:=M) (e.map w) (e.map R) (e.map κ) (e.map κ) (e.map D) := by
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection W I κ
  obtainₛ A,axis := ⟪κ × w⟫ using I
  obtainₛ U,cube := ⟪A × κ⟫ using I
  obtain ⟨u,inA⟩ := ZF.infinite_product_l I W hw inf ⟨id,inj⟩ inf.2 axis
  obtain ⟨j,inU⟩ := ZF.infinite_product_l I W hw inf ⟨u,inA⟩ ⟨id,inj⟩ cube
  obtain ⟨P,H,_pw,chart,all⟩ := gh_ambient_subset_chart_in_full_model Z W e real ad ord fn onto inU
  exact nativeArrayDecoder Z W e axis cube chart all

/-- In ZF+AD the raw *full* decoder exists at every infinite cardinal
below Θ. Good coding is stronger, so this does not imply that every
such cardinal is a strong partition cardinal. -/
theorem gh_full_length_decoder {w R κ θ : M.Domain} (real : Baire_d J w R) (ad : AD_d J)
    (th : Theta J R θ) (inf : M.IsInfiniteCardinal J w κ) (kt : M.mem κ θ) :
    ∃ D, GhDecoder (M:=M) w R κ κ D := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨f,inj⟩ := inf.2
  obtain ⟨i,ik,_⟩ := inj.1.2.2 z zw
  obtain ⟨F,fn,onto⟩ : ∃ F, M.IsSetFunctionFromTo J F R κ ∧ M.IsSetSurjectiveOnto J F R κ :=
    Classical.byContradiction fun no => th.2.2 κ kt ⟨⟨i,ik⟩,no⟩
  exact gh_full_length_native_decoder Z Z (FullMap.identity M) real ad real.1 inf inf.1.1 fn onto

#print axioms gh_full_length_native_decoder
#print axioms gh_full_length_decoder
end UltimateL.Intro.RankMarker
