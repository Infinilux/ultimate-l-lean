import ColumnVpSelector
import UltimateL_WoodinGHPackedLetters
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpRow / vpRow_m (q i n p b s) in M :=
  ⟪∃ a c d,rd_entry0_sat_l(i,a,q) ∧ kpair0_sat_l(a,n,c) ∧
    kpair0_sat_l(c,p,d) ∧ kpair0_sat_l(d,b,s)⟫
set_predicate VpTapeReal / vpTapeReal_m (q i n) in M := ⟪∃ p b s,VpRow(q,i,n,p,b,s)⟫
set_predicate VpTapePlay / vpTapePlay_m (q i p) in M := ⟪∃ n b s,VpRow(q,i,n,p,b,s)⟫
set_predicate VpTapeEnum / vpTapeEnum_m (q i b) in M := ⟪∃ n p s,VpRow(q,i,n,p,b,s)⟫
set_predicate VpTapeSelect / vpTapeSelect_m (q i s) in M := ⟪∃ n p b,VpRow(q,i,n,p,b,s)⟫
set_predicate VpTapeH / vpTapeH_m (q i p) in M :=
  ⟪∃ j,VpTapeEnum(q,i,j) ∧ VpTapePlay(q,j,p)⟫

include Z in
theorem vp_row_iff {q y play h s a b : M.Domain}
    (inner : Td_zip_d h s a) (mid : Td_zip_d play a b) (outer : Td_zip_d y b q) :
    ∀ i n p j k,VpRow (M:=M) q i n p j k ↔
      Rd_entry_d i n y ∧ Rd_entry_d i p play ∧ Rd_entry_d i j h ∧ Rd_entry_d i k s := by
  intro i n p j k
  constructor
  · rintro ⟨v,c,d,iv,vc,cd,djk⟩
    obtain ⟨n',c',in',ic',vc'⟩ := (outer i v).mp iv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vc vc'
    obtain ⟨p',d',ip',id',cd'⟩ := (mid i c).mp ic'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cd cd'
    obtain ⟨j',k',ij',ik',djk'⟩ := (inner i d).mp id'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M djk djk'
    exact ⟨in',ip',ij',ik'⟩
  · rintro ⟨yn,ip,ij,ik⟩
    obtain ⟨d,djk⟩ := J.total j k
    obtain ⟨c,cd⟩ := J.total p d
    obtain ⟨v,vc⟩ := J.total n c
    exact ⟨v,c,d,(outer i v).mpr ⟨n,c,yn,(mid i c).mpr ⟨p,d,ip,(inner i d).mpr ⟨j,k,ij,ik,djk⟩,cd⟩,vc⟩,vc,cd,djk⟩

structure VpTapeMatches (q y play h s : M.Domain) : Prop where
  real : ∀ i n,VpTapeReal (M:=M) q i n ↔ Rd_entry_d i n y
  playRead : ∀ i p,VpTapePlay (M:=M) q i p ↔ Rd_entry_d i p play
  enum : ∀ i b,VpTapeEnum (M:=M) q i b ↔ Rd_entry_d i b h
  select : ∀ i k,VpTapeSelect (M:=M) q i k ↔ Rd_entry_d i k s
  filter : ∀ i p,VpTapeH (M:=M) q i p ↔ VpHEntry (M:=M) play h i p

include Z in
theorem vp_tape_matches {w Q q y play h s a b : M.Domain}
    (yf : M.IsSetFunctionFromTo J y w w) (pf : M.IsSetFunctionFromTo J play w Q)
    (hf : M.IsSetFunctionFromTo J h w w) (sf : M.IsSetFunctionFromTo J s w w)
    (inner : Td_zip_d h s a) (mid : Td_zip_d play a b) (outer : Td_zip_d y b q) :
    VpTapeMatches (M:=M) q y play h s := by
  have row := vp_row_iff Z inner mid outer
  have real : ∀ i n,VpTapeReal (M:=M) q i n ↔ Rd_entry_d i n y := by
    intro i n
    constructor
    · rintro ⟨p,j,k,r⟩; exact ((row i n p j k).mp r).1
    · intro rn
      have iw := yf.input_mem_of_pairMember rn
      obtain ⟨p,_,ip⟩ := pf.2.2 i iw
      obtain ⟨j,_,ij⟩ := hf.2.2 i iw
      obtain ⟨k,_,ik⟩ := sf.2.2 i iw
      exact ⟨p,j,k,(row i n p j k).mpr ⟨rn,ip,ij,ik⟩⟩
  have playRead : ∀ i p,VpTapePlay (M:=M) q i p ↔ Rd_entry_d i p play := by
    intro i p
    constructor
    · rintro ⟨n,j,k,r⟩; exact ((row i n p j k).mp r).2.1
    · intro ip
      have iw := pf.input_mem_of_pairMember ip
      obtain ⟨n,_,rn⟩ := yf.2.2 i iw
      obtain ⟨j,_,ij⟩ := hf.2.2 i iw
      obtain ⟨k,_,ik⟩ := sf.2.2 i iw
      exact ⟨n,j,k,(row i n p j k).mpr ⟨rn,ip,ij,ik⟩⟩
  have en : ∀ i j,VpTapeEnum (M:=M) q i j ↔ Rd_entry_d i j h := by
    intro i j
    constructor
    · rintro ⟨n,p,k,r⟩; exact ((row i n p j k).mp r).2.2.1
    · intro ij
      have iw := hf.input_mem_of_pairMember ij
      obtain ⟨n,_,rn⟩ := yf.2.2 i iw
      obtain ⟨p,_,ip⟩ := pf.2.2 i iw
      obtain ⟨k,_,ik⟩ := sf.2.2 i iw
      exact ⟨n,p,k,(row i n p j k).mpr ⟨rn,ip,ij,ik⟩⟩
  have sel : ∀ i k,VpTapeSelect (M:=M) q i k ↔ Rd_entry_d i k s := by
    intro i k
    constructor
    · rintro ⟨n,p,j,r⟩; exact ((row i n p j k).mp r).2.2.2
    · intro ik
      have iw := sf.input_mem_of_pairMember ik
      obtain ⟨n,_,rn⟩ := yf.2.2 i iw
      obtain ⟨p,_,ip⟩ := pf.2.2 i iw
      obtain ⟨j,_,ij⟩ := hf.2.2 i iw
      exact ⟨n,p,j,(row i n p j k).mpr ⟨rn,ip,ij,ik⟩⟩
  exact ⟨real,playRead,en,sel,fun i p=>⟨fun ⟨j,ij,jp⟩=>⟨j,(en i j).mp ij,(playRead j p).mp jp⟩,
    fun ⟨j,ij,jp⟩=>⟨j,(en i j).mpr ij,(playRead j p).mpr jp⟩⟩⟩

include Z in
theorem vp_pack_tape {w Q A B D y play h s : M.Domain}
    (a : M.IsCartesianProduct J A w w) (b : M.IsCartesianProduct J B Q A)
    (d : M.IsCartesianProduct J D w B) (yf : Fn0_d w w y) (pf : Fn0_d w Q play)
    (hf : Fn0_d w w h) (sf : Fn0_d w w s) :
    ∃ q,Fn0_d w D q ∧ VpTapeMatches (M:=M) q y play h s ∧ ∃ v,Fn0_d w B v ∧ Td_zip_d y v q := by
  obtain ⟨u,uf,zu⟩ := td_zip_exists_l Z a hf sf
  obtain ⟨v,vf,zv⟩ := td_zip_exists_l Z b pf uf
  obtain ⟨q,qf,zq⟩ := td_zip_exists_l Z d yf vf
  exact ⟨q,qf,vp_tape_matches Z (fn0_function_l K yf) (fn0_function_l K pf) (fn0_function_l K hf)
    (fn0_function_l K sf) zu zv zq,v,vf,zq⟩

include Z in
theorem vp_unpack_tape {w Q A B D q : M.Domain}
    (a : M.IsCartesianProduct J A w w) (b : M.IsCartesianProduct J B Q A)
    (d : M.IsCartesianProduct J D w B) (qf : Fn0_d w D q) :
    ∃ y play h s v,Fn0_d w w y ∧ Fn0_d w Q play ∧ Fn0_d w w h ∧ Fn0_d w w s ∧
      Fn0_d w B v ∧ Td_zip_d y v q ∧ VpTapeMatches (M:=M) q y play h s := by
  -- gh_unpack has ω as the first component; the general two-coordinate decoding is native.
  have unpack {X Y P x : M.Domain} (prod : M.IsCartesianProduct J P X Y) (xf : Fn0_d w P x) :
      ∃ p r,Fn0_d w X p ∧ Fn0_d w Y r ∧ Td_zip_d p r x := by
    obtain ⟨f,g,ff,fg,read⟩ := cl_pair_maps_l Z prod
    have fx := fn0_function_l K xf
    obtain ⟨p,pf,tp⟩ := ZF.fseq_compose_l J Z ff fx
    obtain ⟨r,rf,tr⟩ := ZF.fseq_compose_l J Z fg fx
    exact ⟨p,r,fn0_of_function_l K pf,fn0_of_function_l K rf,td_zip_of_recode_l Z prod ff fg read fx tp tr⟩
  obtain ⟨y,v,yf,vf,zq⟩ := unpack d qf
  obtain ⟨play,u,pf,uf,zv⟩ := unpack b vf
  obtain ⟨h,s,hf,sf,zu⟩ := unpack a uf
  exact ⟨y,play,h,s,v,yf,pf,hf,sf,vf,zq,vp_tape_matches Z (fn0_function_l K yf)
    (fn0_function_l K pf) (fn0_function_l K hf) (fn0_function_l K sf) zu zv zq⟩

#print axioms vp_pack_tape
#print axioms vp_unpack_tape
end UltimateL.RouteCol
